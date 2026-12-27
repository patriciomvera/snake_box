import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23775 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087801416) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 105012756086796) (lf 57727649128487) (lf 57727649128487)) (node (lf 118211661586583) (lf 909804095509135372) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 127557308350568) (lf 1056879) (lf 1056879))) (node (node (lf 13624500363) (lf 105562780532752) (lf 13624500363) (lf 13624500363)) (node (lf 134153036513428) (lf 12818186276) (lf 134153036513428) (lf 134153036513428)) (node (lf 1990819) (lf 936857584076898324) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 14295408773) (lf 864786797241417768) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922748) (lf 13960208432) (lf 140750441922748) (lf 140750441922748)) (node (lf 13429788193594314408036) (lf 1044926379994841126) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139)) (node (node (lf 188431) (lf 105565599105082) (lf 188431) (lf 188431)) (node (lf 8191291231262545068174) (lf 122609506762822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443547861) (lf 1098999267303784498) (lf 16443547861) (lf 16443547861)) (lf 13087801368))) (node (node (node (lf 1597587) (lf 963883583041880142) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 114362028228620) (lf 15772115115) (lf 15772115115)) (node (lf 138003407855819) (lf 909804095509299212) (lf 138003407855819) (lf 138003407855819)) (lf 2023663)) (node (node (lf 3154239495) (lf 85766739034136) (lf 3154239495) (lf 3154239495)) (node (lf 31339772715033) (lf 122609640030244) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443547845) (lf 91263223513124) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 1261025489527685140) (lf 92365419773992) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 116561454579844) (lf 120959098306610) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974385) (lf 882803388063301680) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 1826959) (lf 136352327729224) (lf 1826959) (lf 1826959)) (node (lf 102158438002440724053245970) (lf 111063493083210) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 13959528504) (lf 2039929) (lf 2039929)) (lf 107212853280796))) (node (node (node (lf 4764852231) (lf 1135026965952036954) (lf 4764852231) (lf 4764852231)) (node (lf 855780147877691534) (lf 860278798225293332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138553297895580) (lf 114358605414412) (lf 138553297895580) (lf 138553297895580)) (lf 17249018049)) (node (node (lf 9731956877) (lf 136352327729176) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 882810541465698342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 13959102500) (lf 1908841) (lf 1908841)) (lf 3277117)) (node (node (lf 8043618171440365453450) (lf 8855274920576303972398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 180324806475844) (lf 134153237332024) (lf 180324806475844) (lf 180324806475844)) (node (lf 7986896979) (lf 120959567183920) (lf 7986896979) (lf 7986896979)) (lf 3506553)) (node (node (lf 417827) (lf 1117024661869101168) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 134155385569396) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 945870284111102020) (lf 2056315) (lf 2056315)) (lf 878304193596047406))) (node (node (node (lf 92368641507460) (lf 1134986279256260624) (lf 92368641507460) (lf 92368641507460)) (node (lf 11289920815357025861650) (lf 122609506353172) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 882786895388868628) (lf 942183) (lf 942183)) (lf 3293461)) (node (node (lf 12013723795) (lf 864791194482688028) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 882798991828877354) (lf 16980123837) (lf 16980123837)) (node (lf 1080992019110461608) (lf 111057922768932) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391821)) (node (node (lf 121506840682645) (lf 864793395250806838) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730061) (lf 945863686705791044) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867109) (lf 7453367409167124955186) (lf 68727597867109) (lf 68727597867109)) (lf 878304191582781456)) (node (node (lf 100617059377319) (lf 1135024762163822678) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832803989) (lf 134155184103540) (lf 14832803989) (lf 14832803989)) (node (lf 70926889558125) (lf 120960239353930) (lf 70926889558125) (lf 70926889558125)) (lf 963877534855512118)))) (node (node (node (node (lf 1106053) (lf 117660831973462) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 105012756152332) (lf 57728185999397) (lf 57728185999397)) (node (lf 16644751572) (lf 76973061996556) (lf 16644751572) (lf 16644751572)) (node (lf 974959) (lf 120960372801618) (lf 974959) (lf 974959))) (node (node (lf 86321394720907) (lf 981890281547448336) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508531) (lf 12818251812) (lf 65424767508531) (lf 65424767508531)) (node (lf 7315726437) (lf 9002920916466635718676) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 1677910023) (lf 864791195287994408) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 14967078960) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 1044949473900167206) (lf 7449927727) (lf 7449927727)) (lf 3408225)) (node (node (lf 1319067) (lf 1116998273187381306) (lf 1319067) (lf 1319067)) (node (lf 132505178595473) (lf 122610312069190) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 909834881834975288) (lf 8121147447) (lf 8121147447)) (lf 117658683621400))) (node (node (node (lf 2483134469) (lf 981901280086278228) (lf 2483134469) (lf 2483134469)) (node (lf 12617859212) (lf 1004418175020449804) (lf 12617859212) (lf 12617859212)) (node (lf 8191345281055680184474) (lf 936856484028383244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445859000902036996286)) (node (node (lf 11745239183) (lf 837765192095219736) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058262908968) (lf 127556167467044) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7047274567) (lf 1044926379994693668) (lf 7047274567) (lf 7047274567)) (lf 3326259)) (node (node (lf 3959660571) (lf 927833888658145320) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 105015306715186) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209264) (lf 108856349229104) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3457393)) (node (node (lf 2214830097) (lf 1135020368680943694) (lf 2214830097) (lf 2214830097)) (node (lf 133605092925651) (lf 115462681124946) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515448) (lf 134148204101688) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 981891931620196380))) (node (node (node (lf 1237127) (lf 1117024662070427760) (lf 1237127) (lf 1237127)) (node (lf 26941189333009) (lf 860285395295158292) (lf 26941189333009) (lf 26941189333009)) (node (lf 778327) (lf 120955675181068) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 14026940557) (lf 138546787188760) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860061) (lf 945847187588923430) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500509225) (lf 7248216100) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 33537050976269) (lf 954868685796442158) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107553867) (lf 1004410481660166204) (lf 6107553867) (lf 6107553867)) (node (lf 16846332147) (lf 115462680231984) (lf 16846332147) (lf 16846332147)) (lf 3391869)) (node (node (lf 1315073083908046852) (lf 119853210615880) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327135043605) (lf 1044950575089516626) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 1098992671441977412) (lf 16980599027) (lf 16980599027)) (lf 107215270035502))) (node (node (node (lf 1138699) (lf 756683907067609104) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 120959098060820) (lf 12550824083) (lf 12550824083)) (node (lf 1925349) (lf 7231925398996240449556) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 14161436819) (lf 927847086824210460) (lf 14161436819) (lf 14161436819)) (node (lf 2072765) (lf 120959098241066) (lf 2072765) (lf 2072765)) (node (lf 1925227) (lf 120960372588580) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 121506572181645) (lf 954868686333313078) (lf 121506572181645) (lf 121506572181645)) (node (lf 182526178525196) (lf 120959433171012) (lf 182526178525196) (lf 182526178525196)) (node (lf 13724936103172250681428) (lf 8560172053591711318066) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 954870333050617872)) (node (node (lf 127005875314855) (lf 105014501302310) (lf 127005875314855) (lf 127005875314855)) (node (lf 134705007206597) (lf 127550597431391) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025499227553852) (lf 990907380299087946) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 1116999922186387510)))) (node (node (node (node (lf 1597573) (lf 131954281570416) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 882782499154460684) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 882782497342357516) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1099005860212736104) (lf 2105591) (lf 2105591))) (node (node (lf 10537279629) (lf 1135012668878323728) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407757334) (lf 108864469516324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 1098992668220751892) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 12282159251) (lf 105564391145512) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 134155384815664) (lf 1614019) (lf 1614019)) (node (lf 16175194319) (lf 7231925411090868355114) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 1826977) (lf 1116994970222919738) (lf 1826977) (lf 1826977)) (node (lf 131955422773392) (lf 122608834936902) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130775) (lf 107759387836472) (lf 16712130775) (lf 16712130775)) (lf 131954482479128))) (node (node (node (lf 4630814725) (lf 981902379597906006) (lf 4630814725) (lf 4630814725)) (node (lf 1540236) (lf 1044940126306500620) (lf 1540236) (lf 1540236)) (node (lf 139103053766869) (lf 936857583540027404) (lf 139103053766869) (lf 139103053766869)) (lf 8658067553)) (node (node (lf 13892968591) (lf 927841584031383576) (lf 13892968591) (lf 13892968591)) (node (lf 94902964506261946789871642) (lf 134153237332004) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16577798375) (lf 13959036964) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 10537361547) (lf 1134999473396383784) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 13960208440) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507124957392) (lf 7248216112) (lf 132507124957392) (lf 132507124957392)) (lf 3178869)) (node (node (lf 6509830161) (lf 1135023667215827028) (lf 6509830161) (lf 6509830161)) (node (lf 133605361377491) (lf 14765654111) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 990902981312987196) (lf 136905775554793) (lf 136905775554793)) (lf 1135014318951071772))) (node (node (node (lf 13355835527) (lf 783705503086870544) (lf 13355835527) (lf 13355835527)) (node (lf 1369121227842846736) (lf 882786897200971796) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1827023) (lf 882786895388770324) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 1204243) (lf 864783497901178908) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 1044926379995160614) (lf 1548475) (lf 1548475)) (node (lf 136905372803303) (lf 120959432949796) (lf 136905372803303) (lf 136905372803303)) (lf 3162439)) (node (node (lf 10478020865789331144716) (lf 1116998272382074926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 129207314800843) (lf 1044940129527726140) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 134154378182704) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 1315106069256880132) (lf 138546787385416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14295916741) (lf 122609640243282) (lf 14295916741) (lf 14295916741)) (node (lf 16846315739) (lf 1044942872938086468) (lf 16846315739) (lf 16846315739)) (lf 1116999921649516590))) (node (node (node (lf 9597722763) (lf 783705504831881232) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 1044916484390510612) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925351) (lf 114359141859348) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 15944596496389) (lf 1080969474155085852) (lf 15944596496389) (lf 15944596496389)) (node (lf 516155) (lf 122606955888682) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 127550597431332) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 8117414157133615939732) (lf 1080969475899916342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12322920488879339913230) (lf 107759388057668) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114419) (lf 990902980641898546) (lf 16712114419) (lf 16712114419)) (lf 1080971122617221136)) (node (node (lf 8486285992611741450374) (lf 1004384090159480844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 134155384815724) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 1044946171472969802) (lf 141304224719069) (lf 141304224719069)) (lf 954870335869190202)))) (node (node (node (node (lf 1597575) (lf 138551351017539) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 909832137485139980) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 76973062094860) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 1140973575) (lf 1134986279256653840) (lf 1140973575) (lf 1140973575)) (node (lf 855784546461073558) (lf 13959421988) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564517) (lf 1098999265290518548) (lf 7852564517) (lf 7852564517)) (lf 3211569)) (node (node (lf 14429905047) (lf 105564391342120) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 891817741525762098) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 936856486041649194) (lf 16040911055) (lf 16040911055)) (lf 3309923)) (node (node (lf 1826971) (lf 116561118134344) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 945866978798223434) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 120959835652152) (lf 16577781975) (lf 16577781975)) (lf 878297595318222876))) (node (node (node (lf 10000375941) (lf 1135024766928781398) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1098983321835044876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138553297944788) (lf 9002920912068589207564) (lf 138553297944788) (lf 138553297944788)) (lf 17249050873)) (node (node (lf 1225005488064806924) (lf 116561118134296) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 103916399583387) (lf 105014500917286) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 120958224842788) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 14698111123) (lf 7822239238048180518958) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 14765514808) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990771) (lf 120959432949808) (lf 1990771) (lf 1990771)) (lf 3252619)) (node (node (lf 105563922071696) (lf 1135024766727454806) (lf 105563922071696) (lf 105563922071696)) (node (lf 8043744303020015894674) (lf 127558315802728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018101) (lf 936859786321412164) (lf 17249018101) (lf 17249018101)) (lf 107213658783784))) (node (node (node (lf 11342585991) (lf 79169669234704) (lf 11342585991) (lf 11342585991)) (node (lf 1466419) (lf 909808494965243924) (lf 1466419) (lf 1466419)) (node (lf 1585337444088922144) (lf 1098959680723779604) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457297)) (node (node (lf 10134659219) (lf 864786796436111388) (lf 10134659219) (lf 10134659219)) (node (lf 16980091067) (lf 105014769352746) (lf 16980091067) (lf 16980091067)) (node (lf 132506789388457) (lf 114362497417252) (lf 132506789388457) (lf 132506789388457)) (lf 3424585)) (node (node (lf 121506572230805) (lf 1116988373153153070) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576127045770) (lf 909834883244310596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 14764834864) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212047581200)) (node (node (lf 88858040197222780681601030) (lf 1080977167783559246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 134705007206611) (lf 127558113624159) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 1098992671576195142) (lf 16846119099) (lf 16846119099)) (lf 107215270101046))) (node (node (node (lf 11476787339) (lf 864791193677381648) (lf 11476787339) (lf 11476787339)) (node (lf 16443220117) (lf 1098983322371915796) (lf 16443220117) (lf 16443220117)) (node (lf 1990891) (lf 936856484565254164) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 10537312403) (lf 1080949679992668188) (lf 10537312403) (lf 10537312403)) (node (lf 1564859) (lf 12818251824) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 1044926379994775590) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 270351) (lf 1080963973643829302) (lf 270351) (lf 270351)) (node (lf 131405666967751) (lf 1099000917779185732) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114405) (lf 1098992670234017842) (lf 16712114405) (lf 16712114405)) (lf 107214061027352)) (node (node (lf 26940786663461) (lf 1004393985764278284) (lf 26940786663461) (lf 26940786663461)) (node (lf 16577650899) (lf 9002677717688710758412) (lf 16577650899) (lf 16577650899)) (node (lf 1153060609606779068) (lf 115462680445010) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 1080971125435793466))))) (node (node (node (node (node (lf 155655) (lf 113262785462350) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 860285394758287372) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798001593970114710) (lf 114358604824588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 1099005866386817128) (lf 1056863) (lf 1056863))) (node (node (lf 1155085) (lf 927847086018904080) (lf 1155085) (lf 1155085)) (node (lf 16376103060) (lf 105015306240036) (lf 16376103060) (lf 16376103060)) (node (lf 1597603) (lf 990900779605344276) (lf 1597603) (lf 1597603)) (lf 3309861)) (node (node (lf 954848892909928580) (lf 783718698971414568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231151776) (lf 115461539381296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1957999) (lf 936856485773213734) (lf 1957999) (lf 1957999)) (lf 3539291)) (node (node (lf 516119) (lf 954868686601748538) (lf 516119) (lf 516119)) (node (lf 8781650092566125297806) (lf 945864786217418822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040563618513108) (lf 9003056040948131495986) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13086818328))) (node (node (node (lf 7158066364012550996100) (lf 113262784675918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 114358605307916) (lf 15771984011) (lf 15771984011)) (node (lf 138003407855771) (lf 114358604988428) (lf 138003407855771) (lf 138003407855771)) (lf 2023615)) (node (node (lf 5301985295) (lf 105564390883352) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 14765514788) (lf 66524279136297) (lf 66524279136297)) (node (lf 134155989721284) (lf 882796790993436708) (lf 134155989721284) (lf 134155989721284)) (lf 3195187)) (node (node (lf 10330428900450345598996) (lf 1080956277062434856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125357547602052) (lf 122610311905330) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129722695729) (lf 114361155076144) (lf 62129722695729) (lf 62129722695729)) (lf 3309933)) (node (node (lf 8191210140627507527822) (lf 138551351017544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 111057922941002) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122617) (lf 1044950569250865208) (lf 70926621122617) (lf 70926621122617)) (lf 927848736091652124))) (node (node (node (lf 4764917767) (lf 131954482479200) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260774) (lf 747678908379611156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826911) (lf 1098992667683880972) (lf 1826911) (lf 1826911)) (lf 17248952513)) (node (node (lf 114908697059469) (lf 138551351017496) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150620029082) (lf 909832139229970470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642313) (lf 115454224302116) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 1286173) (lf 9297996778346138517550) (lf 1286173) (lf 1286173)) (node (lf 180326886875206) (lf 134155384815672) (lf 180326886875206) (lf 180326886875206)) (node (lf 8255332403) (lf 114362765885488) (lf 8255332403) (lf 8255332403)) (lf 3187075)) (node (node (lf 1368227) (lf 1135039060378615920) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 120960373481554) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 120960239304772) (lf 8389615707) (lf 8389615707)) (lf 105564793585699))) (node (node (node (lf 11275387012) (lf 6420169578360718196752) (lf 11275387012) (lf 11275387012)) (node (lf 12550856883) (lf 945860935041040404) (lf 12550856883) (lf 12550856883)) (node (lf 942187) (lf 114359141793812) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 14161207443) (lf 819740898920677404) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 891817740988891178) (lf 16980123837) (lf 16980123837)) (node (lf 1117020816129425576) (lf 14765654052) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359055)) (node (node (lf 121506840682637) (lf 837769591081353270) (lf 121506840682637) (lf 121506840682637)) (node (lf 7315480589) (lf 945863680263340100) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867093) (lf 936856486578520114) (lf 68727597867093) (lf 68727597867093)) (lf 105564056190992)) (node (node (lf 96218610196615) (lf 1117012562409160794) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443416773) (lf 134155183489119) (lf 16443416773) (lf 16443416773)) (node (lf 68727329366077) (lf 1044949476316086346) (lf 68727329366077) (lf 68727329366077)) (lf 981891933365026870)))) (node (node (node (node (lf 1138821) (lf 119859855229018) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 860290892316508172) (lf 57728186064937) (lf 57728186064937)) (node (lf 16644751572) (lf 936839991353720844) (lf 16644751572) (lf 16644751572)) (node (lf 974943) (lf 1098993765584830546) (lf 974943) (lf 974943))) (node (node (lf 9731940491) (lf 105562780729360) (lf 9731940491) (lf 9731940491)) (node (lf 30239992635415) (lf 105015977410596) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852597349) (lf 120960238911508) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 3691192343) (lf 8855256902879259574312) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 127556167467056) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 114360350244902) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 1319063) (lf 1135012671696896058) (lf 1319063) (lf 1319063)) (node (lf 16107839694) (lf 1044943972181205062) (lf 16107839694) (lf 16107839694)) (node (lf 7986667575) (lf 114362363183160) (lf 7986667575) (lf 7986667575)) (lf 117660831105048))) (node (node (node (lf 4630618117) (lf 116561319559252) (lf 4630618117) (lf 4630618117)) (node (lf 1540266) (lf 120959097995276) (lf 1540266) (lf 1540266)) (node (lf 9224371956933029675162) (lf 990899679556829196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473)) (node (node (lf 13892722831) (lf 105564793585688) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 127550328922148) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 114360618139684) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 6107144219) (lf 8043735271623384268840) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 107764957872184) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192074449) (lf 111055640920112) (lf 132507192074449) (lf 132507192074449)) (lf 3482023)) (node (node (lf 6509830173) (lf 116561118232660) (lf 6509830173) (lf 6509830173)) (node (lf 118211795902611) (lf 115462680338514) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872496543863466164280) (lf 7453367414664683094076) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212853477404))) (node (node (node (lf 1368199) (lf 1135039060579942512) (lf 1368199) (lf 1368199)) (node (lf 62125695688745) (lf 105013293023252) (lf 62125695688745) (lf 62125695688745)) (node (lf 778319) (lf 1098999264753647628) (lf 778319) (lf 778319)) (lf 3219847)) (node (node (lf 114909770817677) (lf 1117009263874179096) (lf 114909770817677) (lf 114909770817677)) (node (lf 173731159187484) (lf 120959098208294) (lf 173731159187484) (lf 173731159187484)) (node (lf 108807751488355205487820840) (lf 909834881834975268) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260741)) (node (node (lf 10477894764999764770828) (lf 963875885051199534) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7181393995) (lf 114361826533436) (lf 7181393995) (lf 7181393995)) (node (lf 16443662547) (lf 14765654064) (lf 16443662547) (lf 16443662547)) (lf 3416479)) (node (node (lf 1315106069458231330) (lf 1117012562409111624) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1531270608053633044) (lf 1044950569250971730) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980599019) (lf 990907379896434756) (lf 16980599019) (lf 16980599019)) (lf 954870335063883822))) (node (node (node (lf 2885787659) (lf 6715398548333900709904) (lf 2885787659) (lf 2885787659)) (node (lf 16308986035) (lf 120956211945492) (lf 16308986035) (lf 16308986035)) (node (lf 1990885) (lf 990889784488902676) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 954868684588482588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091037) (lf 122610311839786) (lf 16980091037) (lf 16980091037)) (node (lf 7315742795) (lf 1044950569250865188) (lf 7315742795) (lf 7315742795)) (lf 3162451)) (node (node (lf 121508719730837) (lf 963875885588070454) (lf 121508719730837) (lf 121508719730837)) (node (lf 1695823) (lf 122610312052804) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316500) (lf 9002893911361545863218) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 963877532305375248)) (node (node (lf 127005875364007) (lf 14967078975) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330671253) (lf 1099005865245966440) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025498824900668) (lf 1044956073385853002) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 1135014320695902262)))) (node (node (node (node (lf 1138823) (lf 131954483134576) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 1004410478438940684) (lf 32438747488267) (lf 32438747488267)) (node (lf 67626072694859) (lf 909804095509233676) (lf 67626072694859) (lf 67626072694859)) (lf 2105583)) (node (node (lf 10537246853) (lf 79171280240656) (lf 10537246853) (lf 10537246853)) (node (lf 100617327796375) (lf 111063492804644) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 990907376675209236) (lf 7315693637) (lf 7315693637)) (lf 3326251)) (node (node (lf 14429642899) (lf 927847087629516840) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 105015306289202) (lf 1630403) (lf 1630403)) (node (lf 16175194287) (lf 990889785965297706) (lf 16175194287) (lf 16175194287)) (lf 3539297)) (node (node (lf 1269911) (lf 927843784262795322) (lf 1269911) (lf 1269911)) (node (lf 131955422773392) (lf 1098987173548294214) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130743) (lf 114362497417272) (lf 16712130743) (lf 16712130743)) (lf 136352529055768))) (node (node (node (lf 1155205) (lf 117660831187030) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 105012756578316) (lf 1433647) (lf 1433647)) (node (lf 121510733455517) (lf 936859782563315724) (lf 121510733455517) (lf 121510733455517)) (lf 8658034801)) (node (node (lf 1187857) (lf 105565598990360) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 134148203995172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 127550328537124) (lf 15638257863) (lf 15638257863)) (lf 3211577)) (node (node (lf 12550643867) (lf 9150666016837537234984) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 13959422008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140753663541456) (lf 909834881834975280) (lf 140753663541456) (lf 140753663541456)) (lf 3277173)) (node (node (lf 10805813393) (lf 117660629860438) (lf 10805813393) (lf 10805813393)) (node (lf 133605092909203) (lf 14967079120) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 909830486070214716) (lf 16712130805) (lf 16712130805)) (lf 878304193193394216))) (node (node (node (lf 11208417415) (lf 819734300642705424) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862660497448) (lf 1004410478975811604) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 193522637217886) (lf 114359141695508) (lf 193522637217886) (lf 193522637217886)) (lf 3482023)) (node (node (lf 3422724115) (lf 756690504137375772) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 105014501408806) (lf 12685107357) (lf 12685107357)) (node (lf 132506789404841) (lf 1044942872669356068) (lf 132506789404841) (lf 132506789404841)) (lf 3211591)) (node (node (lf 10478020867438799912972) (lf 1135012670891589678) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 120410416439435) (lf 891820491177246788) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 120960372588592) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 1368103) (lf 1117024657037197384) (lf 1368103) (lf 1368103)) (node (lf 16443416787) (lf 1098993770618060882) (lf 16443416787) (lf 16443416787)) (node (lf 16846315707) (lf 1098986069003436100) (lf 16846315707) (lf 16846315707)) (lf 1135014320159031342))) (node (node (node (lf 10403029131) (lf 8855220860888101011472) (lf 10403029131) (lf 10403029131)) (node (lf 12685041813) (lf 105013293449236) (lf 12685041813) (lf 12685041813)) (node (lf 1990887) (lf 120956211626004) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 46731190542357) (lf 1116998271174115356) (lf 46731190542357) (lf 46731190542357)) (node (lf 516151) (lf 1098983323848310826) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 134148204101668) (lf 16040943787) (lf 16040943787)) (lf 3342675)) (node (node (lf 8117414157133615939724) (lf 1116998272918945846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300615) (lf 122608700719172) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549875) (lf 9002920932959310135346) (lf 16980549875) (lf 16980549875)) (lf 1116999919636250640)) (node (node (lf 8486322021408760414342) (lf 105012755988492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12618104422856248672278) (lf 666609714423037964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224522429) (lf 1098989367538319434) (lf 141304224522429) (lf 141304224522429)) (lf 963877535123947578)))) (node (node (node (node (lf 1204363) (lf 138551552901244) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 909804096918732812) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139083) (lf 936846588423585804) (lf 138003542139083) (lf 138003542139083)) (lf 2056431)) (node (node (lf 3154255887) (lf 963849491537641488) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161190) (lf 14966980644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778560549) (lf 9003056024455457079316) (lf 6778560549) (lf 6778560549)) (lf 3244337)) (node (node (lf 963870385950048390) (lf 1080969474960392232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5704851525) (lf 114362028539954) (lf 5704851525) (lf 5704851525)) (node (lf 16040911023) (lf 114360618680362) (lf 16040911023) (lf 16040911023)) (lf 3342691)) (node (node (lf 1237135) (lf 119859653066824) (lf 1237135) (lf 1237135)) (node (lf 63227757764691) (lf 120959835824202) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781943) (lf 111057922768952) (lf 16577781943) (lf 16577781943)) (lf 878301993364799516))) (node (node (node (lf 13221601413) (lf 119859854442586) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 1098955282677751820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510666338460) (lf 945870280353005580) (lf 121510666338460) (lf 121510666338460)) (lf 17249050865)) (node (node (lf 10035244966473436872716) (lf 119859653066776) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 138001394393259) (lf 860285396503117862) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 1098976173398310948) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 12550627467) (lf 864793394713935918) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 127556167467064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255348851) (lf 107759387836464) (lf 8255348851) (lf 8255348851)) (lf 3375481)) (node (node (lf 303139) (lf 131954281152608) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 13959528543) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114409) (lf 990902981849858116) (lf 16712114409) (lf 16712114409)) (lf 1080971124227833896))) (node (node (node (lf 11342585989) (lf 79171279847440) (lf 11342585989) (lf 11342585989)) (node (lf 63225878470707) (lf 1004413777510744084) (lf 63225878470707) (lf 63225878470707)) (node (lf 1585337444088922144) (lf 9002758786880050085908) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522833)) (node (node (lf 10403094675) (lf 783712101901647900) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021021) (lf 860285396771553322) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835899561) (lf 114362765885476) (lf 136904835899561) (lf 136904835899561)) (lf 3457353)) (node (node (lf 121506572230797) (lf 1135002771931070510) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173196812426) (lf 114362364190788) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 134148204101680) (lf 2007157) (lf 2007157)) (lf 878287698908119056)) (node (node (lf 88859811120685952419553314) (lf 981901273442500692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 121510330785941) (lf 14765514860) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298289549712696230074) (lf 1044956073117417542) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214598111286))) (node (node (node (lf 13624270987) (lf 819734301850910736) (lf 13624270987) (lf 13624270987)) (node (lf 12617924756) (lf 1099000914557960212) (lf 12617924756) (lf 12617924756)) (node (lf 1925315) (lf 990899680093700116) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 14295408787) (lf 1116978477548503068) (lf 14295408787) (lf 14295408787)) (node (lf 1564855) (lf 107764957872176) (lf 1564855) (lf 1564855)) (node (lf 7584194667) (lf 7231925408891845099558) (lf 7584194667) (lf 7584194667)) (lf 3359067)) (node (node (lf 778273) (lf 1135007169977581622) (lf 778273) (lf 778273)) (node (lf 131405532717255) (lf 909835989198389318) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114389) (lf 990907378688475186) (lf 16712114389) (lf 16712114389)) (lf 107214597963800)) (node (node (lf 31338833174565) (lf 860280996711710732) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430134423) (lf 747674506507878412) (lf 14430134423) (lf 14430134423)) (node (lf 1139548161054572732) (lf 127558114476136) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1116999922454822970))))) (node (node (node (node (node (lf 155659) (lf 116561118134339) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 801717705861644300) (lf 31339370061861) (lf 31339370061861)) (node (lf 16711868629) (lf 120955674591244) (lf 16711868629) (lf 16711868629)) (node (lf 1007735) (lf 134154378182764) (lf 1007735) (lf 1007735))) (node (node (lf 15944059559947) (lf 954868683783176208) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 97862910623780) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 9002902902068126203924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 1237015) (lf 783718700582027304) (lf 1237015) (lf 1237015)) (node (lf 140750441922720) (lf 122609640030256) (lf 140750441922720) (lf 140750441922720)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 778263) (lf 105565599301690) (lf 778263) (lf 778263)) (node (lf 8781650092566125265038) (lf 945864779774967878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 1098976173398786098) (lf 2023543) (lf 2023543)) (lf 113262784528408))) (node (node (node (lf 1089541) (lf 1117005970372755534) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 945860934504169484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407790235) (lf 1044912086343680012) (lf 138003407790235) (lf 138003407790235)) (lf 1958111)) (node (node (lf 9731956875) (lf 1080956277062172696) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 14764728356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 909818389160312868) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 1261038684137005078) (lf 1134999473396187176) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1026937276495052932) (lf 1044940128856637490) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13577380161132323242088) (lf 1098976173398310960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)) (node (node (lf 1318945) (lf 113262583349326) (lf 1318945) (lf 1318945)) (node (lf 102158438020456222074355730) (lf 122609103372362) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 127558113624120) (lf 66528306077753) (lf 66528306077753)) (lf 954870333855924252))) (node (node (node (lf 4765048839) (lf 136352529055840) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 860280997248581652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794719) (lf 990907376138338316) (lf 794719) (lf 794719)) (lf 1157563659344281792)) (node (node (lf 14026940559) (lf 6443040792) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150619963546) (lf 114360350138406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642281) (lf 14764408868) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 15944730714125) (lf 105564793798702) (lf 15944730714125) (lf 15944730714125)) (node (lf 180326886875204) (lf 882810542942093372) (lf 180326886875204) (lf 180326886875204)) (node (lf 7718199347) (lf 120959835652144) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 1400995) (lf 1135043458425127032) (lf 1400995) (lf 1400995)) (node (lf 46734814781461) (lf 120960372695122) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 1044949475913433156) (lf 8389615675) (lf 8389615675)) (lf 105564794544174))) (node (node (node (lf 11275468934) (lf 864776900026007568) (lf 11275468934) (lf 11275468934)) (node (lf 12282388627) (lf 945837291984273428) (lf 12282388627) (lf 12282388627)) (node (lf 106994141370981130044981282) (lf 945837291111579668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 12013756563) (lf 864793393505976348) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472861) (lf 114362028474410) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117024664621465768) (lf 127557308317732) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408207)) (node (node (lf 121508719763613) (lf 105565330669622) (lf 121508719763613) (lf 121508719763613)) (node (lf 7315431437) (lf 1004418178778546244) (lf 7315431437) (lf 7315431437)) (node (lf 112434676557187077582389332) (lf 7748515314347014651954) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107215269789712)) (node (node (lf 127005338443943) (lf 1117024657037197408) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295802005) (lf 134155385667700) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227619436) (lf 114362766164042) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107214598307894)))) (node (node (node (node (lf 1204357) (lf 12886237280) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 846753702135431180) (lf 15637749927) (lf 15637749927)) (node (lf 2031830) (lf 8560036924712169029644) (lf 2031830) (lf 2031830)) (node (lf 115457138689183988937637950) (lf 1099005867192123496) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537246859) (lf 1080969473349779472) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258023) (lf 107764957872164) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 1044949472692207636) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 5838675991) (lf 864793394311282728) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 7248535600) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 1098992669428711462) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 1319055) (lf 102261024423994) (lf 1319055) (lf 1319055)) (node (lf 14027440272) (lf 108864469827654) (lf 14027440272) (lf 14027440272)) (node (lf 16712130803) (lf 120959432949816) (lf 16712130803) (lf 16712130803)) (lf 119859854393368))) (node (node (node (lf 2483200005) (lf 1080980471888609364) (lf 2483200005) (lf 2483200005)) (node (lf 1392780) (lf 120955675074572) (lf 1392780) (lf 1392780)) (node (lf 9224371956933029609626) (lf 8560172032700990390284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067577)) (node (node (lf 11745222795) (lf 95662343831576) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 12818677796) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 3758489636) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 6107389979) (lf 1080956277062631464) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 108858027065400) (lf 47834057990151) (lf 47834057990151)) (node (lf 141303419314385) (lf 13959102512) (lf 141303419314385) (lf 141303419314385)) (lf 3506545)) (node (node (lf 2214797329) (lf 1080980471687282772) (lf 2214797329) (lf 2214797329)) (node (lf 120410819158163) (lf 122609641062482) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259417144) (lf 990899682778054716) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080971123422527516))) (node (node (node (lf 1630343) (lf 1135043458626453624) (lf 1630343) (lf 1630343)) (node (lf 62125695688721) (lf 860290892853379092) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 1044912086612508684) (lf 1827035) (lf 1827035)) (lf 3260675)) (node (node (lf 14027071633) (lf 119853210615832) (lf 14027071633) (lf 14027071633)) (node (lf 12953559227) (lf 120957419905062) (lf 12953559227) (lf 12953559227)) (node (lf 108807456308923179341512744) (lf 114362363183140) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)) (node (node (lf 10478020867438799962132) (lf 105564793995310) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6107521035) (lf 120959098388540) (lf 6107521035) (lf 6107521035)) (node (lf 16443662515) (lf 127557308317744) (lf 16443662515) (lf 16443662515)) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 131948912312392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1531287650685190164) (lf 115461539594322) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980599003) (lf 1044956072983199812) (lf 16980599003) (lf 16980599003)) (lf 963877534318641198))) (node (node (node (lf 5033271307) (lf 6862972500923845558288) (lf 5033271307) (lf 5033271307)) (node (lf 16308920467) (lf 122610311659540) (lf 16308920467) (lf 16308920467)) (node (lf 1876163) (lf 9002812830075578630164) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 1220629) (lf 963875883843239964) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 1044940128319766570) (lf 16980091037) (lf 16980091037)) (node (lf 7315742763) (lf 127558113624100) (lf 7315742763) (lf 7315742763)) (lf 3195219)) (node (node (lf 121508719730829) (lf 981890284097585206) (lf 121508719730829) (lf 121508719730829)) (node (lf 61028197556295) (lf 1044942878508122180) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798484) (lf 990900781618610226) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 981891930814890000)) (node (node (lf 6715398561535624495238) (lf 860268902083624972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704470204565) (lf 134153237332076) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245789) (lf 120959835930698) (lf 139105067245789) (lf 139105067245789)) (lf 107215270133818)))) (node (node (node (node (lf 1204359) (lf 136352328081528) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 891817738975625228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12765696389844703002650) (lf 114358604922892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2105567)) (node (node (lf 702640716170477700) (lf 1080943082922901520) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418983) (lf 111057050353700) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693605) (lf 1044956069761974292) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 12282159239) (lf 954868685393788968) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 882810542271004722) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 9002812842170206535722) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 1269903) (lf 981886979791339578) (lf 1269903) (lf 1269903)) (node (lf 16107839632) (lf 114362766057546) (lf 16107839632) (lf 16107839632)) (node (lf 16577880279) (lf 120959567183928) (lf 16577880279) (lf 16577880279)) (lf 138551552344088))) (node (node (node (lf 1220741) (lf 1080981571400237142) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 76973062479884) (lf 26941189349415) (lf 26941189349415)) (node (lf 139103053766813) (lf 990902978091761676) (lf 139103053766813) (lf 139103053766813)) (lf 8658034785)) (node (node (lf 26939175854093) (lf 102259413696536) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124558541550600218) (lf 134155384815652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 134148203610148) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 14698127515) (lf 864791195690647598) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 115461539381304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011731804368) (lf 114362363183152) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309941)) (node (node (lf 12953329821) (lf 1080981571198910550) (lf 12953329821) (lf 12953329821)) (node (lf 133605361344659) (lf 127557309030504) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130793) (lf 936857587298123844) (lf 16712130793) (lf 16712130793)) (lf 107215269986344))) (node (node (node (lf 13355901063) (lf 837748699420622864) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795094032) (lf 891817739512496148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 193520556818464) (lf 120956211462164) (lf 193520556818464) (lf 193520556818464)) (lf 3383707)) (node (node (lf 5570207763) (lf 6715398554930970476572) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 122606687453222) (lf 16980091067) (lf 16980091067)) (node (lf 136904835915945) (lf 107759387836452) (lf 136904835915945) (lf 136904835915945)) (lf 3260743)) (node (node (lf 86322065875085) (lf 95663954657326) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398212802) (lf 891820484734795844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 1098993765584617520) (lf 16846315699) (lf 16846315699)) (lf 3506559)) (node (node (lf 30239724199943) (lf 1135039055815114824) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295916693) (lf 1098993765584724050) (lf 14295916693) (lf 14295916693)) (node (lf 16846250203) (lf 120960239321158) (lf 16846250203) (lf 16846250203)) (lf 878304194132918326))) (node (node (node (lf 11476770955) (lf 9150368766067990708240) (lf 11476770955) (lf 11476770955)) (node (lf 16443220147) (lf 81371108990996) (lf 16443220147) (lf 16443220147)) (node (lf 1892547) (lf 81371108671508) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 10182981044251920580612) (lf 1135012669683630108) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516143) (lf 105015306240048) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 91263223595046) (lf 16846250187) (lf 16846250187)) (lf 3424597)) (node (node (lf 8117414155484147122316) (lf 1135012671428460598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405666967755) (lf 1098986074036666436) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662549) (lf 945870282903142450) (lf 16443662549) (lf 16443662549)) (lf 1135014318145765392)) (node (node (lf 8486322024707295297670) (lf 76972189581324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248573974) (lf 936830095748923404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664395965) (lf 120960373620818) (lf 139104664395965) (lf 139104664395965)) (lf 981891933633462330)))) (node (node (node (node (lf 1597579) (lf 13087014984) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 1004413776973873164) (lf 15772016811) (lf 15772016811)) (node (lf 121510733373595) (lf 9002812825677532119052) (lf 121510733373595) (lf 121510733373595)) (lf 2056415)) (node (node (lf 5301739535) (lf 783712100156669976) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 115461539381284) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443580645) (lf 1098959680724369428) (lf 16443580645) (lf 16443580645)) (lf 3260721)) (node (node (lf 31337759301653) (lf 1116998271979421736) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115941660810297348) (lf 114361155444786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040714415) (lf 1098992669697146922) (lf 16040714415) (lf 16040714415)) (lf 3178857)) (node (node (lf 1564823) (lf 12885688392) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222141603906) (lf 122610312101962) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 14765654072) (lf 16577650871) (lf 16577650871)) (lf 105564056289308))) (node (node (node (lf 13221666949) (lf 1080983770423492698) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 1099000914021089292) (lf 96218744414351) (lf 96218744414351)) (node (lf 1135028616763703452) (lf 120960238845964) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249050817)) (node (node (lf 1225005489071464462) (lf 12885688344) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 102816351084699) (lf 105014500982822) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 107756703383588) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 14698111115) (lf 837765193034842158) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 12818677816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 1098986069003108400) (lf 7852679251) (lf 7852679251)) (lf 3424633)) (node (node (lf 319523) (lf 136352327729248) (lf 319523) (lf 319523)) (node (lf 8929206032956583854226) (lf 134154378797172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018089) (lf 8560199085085080240196) (lf 17249018089) (lf 17249018089)) (lf 1116999921246863400))) (node (node (node (lf 92368641507460) (lf 1080943082922508304) (lf 92368641507460) (lf 92368641507460)) (node (lf 11289668611578869858322) (lf 114362028294164) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 843877) (lf 9002776801278559600660) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 12013707411) (lf 8855220867485170778140) (lf 12013707411) (lf 12013707411)) (node (lf 1581245) (lf 105014769418282) (lf 1581245) (lf 1581245)) (node (lf 136905372803241) (lf 120959835652132) (lf 136905372803241) (lf 136905372803241)) (lf 3490121)) (node (node (lf 88521223348365) (lf 927837187193028654) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 114362363404356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 882803388063350834) (lf 68727597867123) (lf 68727597867123)) (lf 878297594512916496)) (node (node (lf 88859811084653856798556166) (lf 981902372954128470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832804037) (lf 14764834911) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 120959567495238) (lf 2072701) (lf 2072701)) (lf 927848737836482614))) (node (node (node (lf 11476885643) (lf 864793392700669968) (lf 11476885643) (lf 11476885643)) (node (lf 16376103090) (lf 105014500835364) (lf 16376103090) (lf 16376103090)) (node (lf 1925283) (lf 8560172037099036901396) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 10537312389) (lf 963856088607408156) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 122608700391472) (lf 1564847) (lf 1564847)) (node (lf 8389501035) (lf 9002812839971183280166) (lf 8389501035) (lf 8389501035)) (lf 3391835)) (node (node (lf 221207) (lf 981884780768084022) (lf 221207) (lf 221207)) (node (lf 113813078204559) (lf 114362498408518) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 9002956961756329164850) (lf 16980549861) (lf 16980549861)) (lf 107214866432024)) (node (node (lf 57727112241189) (lf 765688908842614796) (lf 57727112241189) (lf 57727112241189)) (node (lf 16577650887) (lf 76969572335628) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609204125884) (lf 14765654124) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1135014320964337722))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561320345684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1004400582834143244) (lf 57727649128485) (lf 57727649128485)) (node (lf 1753300) (lf 1044912086343516172) (lf 1753300) (lf 1753300)) (node (lf 1007727) (lf 1044956073922723922) (lf 1007727) (lf 1007727))) (node (node (lf 1946296333) (lf 963875883037933584) (lf 1946296333) (lf 1946296333)) (node (lf 31339772796967) (lf 122607492284452) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 990902978628632596) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 1677910035) (lf 8855220874082240544808) (lf 1677910035) (lf 1677910035)) (node (lf 1597507) (lf 14765514800) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 8560199068592405823526) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 86441664369572614215221262) (lf 1080969476168351802) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 120959567388742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 114361826246712) (lf 8121147479) (lf 8121147479)) (lf 116561319460888))) (node (node (node (lf 1409392645) (lf 1135020368882270286) (lf 1409392645) (lf 1409392645)) (node (lf 12684976269) (lf 945832893937762316) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956933029675210) (lf 76973062160396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958079)) (node (node (lf 9731956871) (lf 819750793317302296) (lf 9731956871) (lf 9731956871)) (node (lf 66524279021593) (lf 14967078948) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449944167) (lf 114360349671460) (lf 7449944167) (lf 7449944167)) (lf 3309875)) (node (node (lf 1269787) (lf 7822347321140702724136) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 1044932977064927282) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13577380161132323242032) (lf 107756703383600) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3441009)) (node (node (lf 2214830105) (lf 1117005970171428942) (lf 2214830105) (lf 2214830105)) (node (lf 120410953392339) (lf 1098989367538212938) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259515496) (lf 127550597431352) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 963877533110681628))) (node (node (node (lf 1171591) (lf 138551552344160) (lf 1171591) (lf 1171591)) (node (lf 1071961176664227982) (lf 105013292957716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 1044956069225103372) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 10805715085) (lf 131948912115736) (lf 10805715085) (lf 10805715085)) (node (lf 1548349) (lf 945860936248999974) (lf 1548349) (lf 1548349)) (node (lf 62129453998121) (lf 127550328602660) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 33537051025429) (lf 927847088032170030) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 882808887433527356) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 111057922768944) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 1466531) (lf 116554675683400) (lf 1466531) (lf 1466531)) (node (lf 64327135158293) (lf 122610312167506) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 114362363510852) (lf 8255135803) (lf 8255135803)) (lf 105564793757742))) (node (node (node (lf 11275468932) (lf 702640711539064848) (lf 11275468932) (lf 11275468932)) (node (lf 16308953267) (lf 1004418175557320724) (lf 16308953267) (lf 16308953267)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 14161240211) (lf 105563585839132) (lf 14161240211) (lf 14161240211)) (node (lf 1548445) (lf 945860936517435434) (lf 1548445) (lf 1548445)) (node (lf 1117024664621449384) (lf 13959528484) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3440975)) (node (node (lf 103914386137229) (lf 927847088569040950) (lf 103914386137229) (lf 103914386137229)) (node (lf 182526178574348) (lf 120959433957444) (lf 182526178574348) (lf 182526178574348)) (node (lf 13724936103172250681444) (lf 990899682106966066) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 927848735286345744)) (node (node (lf 100616656707719) (lf 1135039055815114848) (lf 100616656707719) (lf 100616656707719)) (node (lf 16443416725) (lf 127556167499880) (lf 16443416725) (lf 16443416725)) (node (lf 14020102025499227619388) (lf 1098992671844630602) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1080971125167358006)))) (node (node (node (node (lf 1335429) (lf 13087801440) (lf 1335429) (lf 1335429)) (node (lf 15570641062) (lf 882810539720867852) (lf 15570641062) (lf 15570641062)) (node (lf 2031828) (lf 76969572433932) (lf 2031828) (lf 2031828)) (node (lf 2105595) (lf 134155183489132) (lf 2105595) (lf 2105595))) (node (node (lf 9731940485) (lf 1116998270368808976) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 107758515421220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 114359142285332) (lf 7047258149) (lf 7047258149)) (lf 3195179)) (node (node (lf 5838921751) (lf 837761894499958824) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 134153237332016) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 1098969576329019430) (lf 16175194343) (lf 16175194343)) (lf 3490145)) (node (node (lf 1564833) (lf 1080966172667084858) (lf 1564833) (lf 1564833)) (node (lf 131955422773392) (lf 108858899685446) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130791) (lf 1044942872669356088) (lf 16712130791) (lf 16712130791)) (lf 13087014936))) (node (node (node (lf 4630683653) (lf 1117009268907638868) (lf 4630683653) (lf 4630683653)) (node (lf 12617859212) (lf 122610311593996) (lf 12617859212) (lf 12617859212)) (node (lf 9224371956382669815962) (lf 9002893890470824935436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569)) (node (node (lf 11745222791) (lf 105565330522136) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 7248535588) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 107756703318052) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 10537361555) (lf 1116985074618466344) (lf 10537361555) (lf 10537361555)) (node (lf 56630687883271) (lf 111063492804664) (lf 56630687883271) (lf 56630687883271)) (node (lf 140753663541480) (lf 127550328602672) (lf 140753663541480) (lf 140753663541480)) (lf 3539313)) (node (node (lf 6509830169) (lf 1117009268706312276) (lf 6509830169) (lf 6509830169)) (node (lf 133604958691475) (lf 14765654207) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710125199416) (lf 882808888305942588) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1116999920441557020))) (node (node (node (lf 11208351879) (lf 702640708586242064) (lf 11208351879) (lf 11208351879)) (node (lf 62125695639569) (lf 882810540257738772) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827031) (lf 1098955282677858316) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 936836693155233932) (lf 138546787385368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953559227) (lf 1044940128051331110) (lf 12953559227) (lf 12953559227)) (node (lf 108807751456828358694338600) (lf 945863679390810148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661)) (node (node (lf 10478020867438799962124) (lf 1080969475363045422) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99740291233317385788735498) (lf 122610311987260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 13959528496) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 136347495694408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832804051) (lf 115455969452114) (lf 14832804051) (lf 14832804051)) (node (lf 16980598971) (lf 120959433277508) (lf 16980598971) (lf 16980598971)) (lf 107214061436974))) (node (node (node (lf 5033517067) (lf 864786795630805008) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 1044940126843371540) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876131) (lf 882786895388934164) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 15944596496403) (lf 105563586035740) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 105014769844266) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 14764834852) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 6936696433977169445004) (lf 105565330866230) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12322920488879339945998) (lf 107764958199876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250566740) (lf 9002902918560800620594) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107212048171024)) (node (node (lf 8486322024707362447522) (lf 666609717040283660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9003002017000365523092) (lf 134148204101727) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067049149) (lf 1098999268914397258) (lf 139105067049149) (lf 139105067049149)) (lf 927848738104918074)))) (node (node (node (node (lf 1335431) (lf 136352529645688) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1004411577950584844) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12765696389844702937114) (lf 120955674689548) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2105535)) (node (node (lf 1171471) (lf 1116971880478736400) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 13960208420) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564549) (lf 120956212051988) (lf 7852564549) (lf 7852564549)) (lf 3178801)) (node (node (lf 14429642887) (lf 963875884648546344) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1004410480989077554) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 114360618254378) (lf 16040943791) (lf 16040943791)) (lf 3260771)) (node (node (lf 1564827) (lf 9298276008120105762874) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 945866985240674378) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 114362765885496) (lf 16577880247) (lf 16577880247)) (lf 878294296783290396))) (node (node (node (lf 1613957) (lf 1117010368419266646) (lf 1613957) (lf 1613957)) (node (lf 26941189349391) (lf 122604942622732) (lf 26941189349391) (lf 26941189349391)) (node (lf 139103053717661) (lf 8560199054298754662412) (lf 139103053717661) (lf 139103053717661)) (lf 8657969249)) (node (node (lf 1224996691971784716) (lf 12885491736) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399648939) (lf 860280998456541222) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 882803388063301668) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 12550627475) (lf 819750794525327406) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 122609640030264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140753663492304) (lf 945863679390810160) (lf 140753663492304) (lf 140753663492304)) (lf 3342709)) (node (node (lf 12953329809) (lf 1117010368217940054) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056162730178) (lf 127557308317791) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303956283625) (lf 9002902928456405270596) (lf 141303956283625) (lf 141303956283625)) (lf 927848736896958504))) (node (node (node (lf 13356032135) (lf 105562780139536) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862660448272) (lf 909832138022010900) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1585337444088922144) (lf 1044916484390027284) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375377)) (node (node (lf 5570453523) (lf 6862972507520915324956) (lf 5570453523) (lf 5570453523)) (node (lf 12685107357) (lf 1098983323579875366) (lf 12685107357) (lf 12685107357)) (node (lf 136905372803301) (lf 1098986069003108388) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 103914386186389) (lf 1080959575597318190) (lf 103914386186389) (lf 103914386186389)) (node (lf 981897982089117834) (lf 909834889686761540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 127558113624112) (lf 16309182643) (lf 16309182643)) (lf 107214597963811)) (node (node (lf 56628540203047) (lf 1135043453861691464) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510330785989) (lf 127558114336872) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250171) (lf 114362497728582) (lf 16846250171) (lf 16846250171)) (lf 105565331415094))) (node (node (node (lf 13624254603) (lf 9297942718657935556624) (lf 13624254603) (lf 13624254603)) (node (lf 16443138197) (lf 122605479493652) (lf 16443138197) (lf 16443138197)) (node (lf 1892515) (lf 1098959680723943444) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 10182981046450943836164) (lf 85768350007324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581247) (lf 122607492284464) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 114360349753382) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 8117414157133615890572) (lf 100062001168438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912858300559) (lf 1098986069003329604) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980582645) (lf 120960239157298) (lf 16980582645) (lf 16980582645)) (lf 107212852920344)) (node (node (lf 1384489) (lf 860278797688422412) (lf 1384489) (lf 1384489)) (node (lf 14430134471) (lf 990873291277369356) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609606975676) (lf 1044950576230367314) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 107214866743354)))) (node (node (node (node (lf 1335443) (lf 954876383787122766) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 114358605045772) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139035) (lf 882782497342423052) (lf 138003542139035) (lf 138003542139035)) (lf 2056383)) (node (node (lf 3154239499) (lf 105563585478680) (lf 3154239499) (lf 3154239499)) (node (lf 1107989974220062870) (lf 115455096930340) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638241477) (lf 91262686642212) (lf 15638241477) (lf 15638241477)) (lf 3309873)) (node (node (lf 31338296188949) (lf 1135012670488936488) (lf 31338296188949) (lf 31338296188949)) (node (lf 125358554259650) (lf 945860937054306354) (lf 125358554259650) (lf 125358554259650)) (node (lf 8855513644349823500462) (lf 1098971775352274986) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 1564815) (lf 131954281152584) (lf 1564815) (lf 1564815)) (node (lf 102157552558725185994768402) (lf 1044946177043005514) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 127557308317752) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107215269888028))) (node (node (node (lf 1105927) (lf 1117012567442522202) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 105013292859412) (lf 131403384971431) (lf 131403384971431)) (node (lf 138553297944732) (lf 1044949472155336716) (lf 138553297944732) (lf 138553297944732)) (lf 17249018097)) (node (node (lf 1225005489071464460) (lf 131954281152536) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 7010609527555859234970) (lf 860290894061338662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 108856349229092) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 14698373275) (lf 837765194645454894) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 7248535608) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679219) (lf 114362497417264) (lf 7852679219) (lf 7852679219)) (lf 3449251)) (node (node (lf 352291) (lf 138551351017568) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 134154378182751) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284712) (lf 9002920942854914785348) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 878301994572759086))) (node (node (node (lf 9664774276) (lf 1116971880478343184) (lf 9664774276) (lf 9664774276)) (node (lf 11289920813158002606098) (lf 114359142178836) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942181) (lf 81367618945044) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 14161191059) (lf 9150368772665060474908) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 882810541734133802) (lf 12953559197) (lf 12953559197)) (node (lf 1117024664621465828) (lf 1044946171204288548) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162443)) (node (node (lf 103914654638229) (lf 9150512897748741242926) (lf 103914654638229) (lf 103914654638229)) (node (lf 7315480645) (lf 122609506746436) (lf 7315480645) (lf 7315480645)) (node (lf 66528306159701) (lf 7305793456577180106802) (lf 66528306159701) (lf 66528306159701)) (lf 878301992559493136)) (node (node (lf 88859811120682653817520134) (lf 1080981565830070358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443482325) (lf 14967079020) (lf 16443482325) (lf 16443482325)) (node (lf 68727732019261) (lf 1098987168515063878) (lf 68727732019261) (lf 68727732019261)) (lf 954870335600754742))) (node (node (node (lf 13624369291) (lf 837748700360425488) (lf 13624369291) (lf 13624369291)) (node (lf 16376021140) (lf 105014769303588) (lf 16376021140) (lf 16376021140)) (node (lf 1990851) (lf 9002893894868871446548) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 14295474325) (lf 6715398561528040243240) (lf 14295474325) (lf 14295474325)) (node (lf 106115624304800) (lf 111063492804656) (lf 106115624304800) (lf 106115624304800)) (node (lf 8389533805) (lf 114360349818918) (lf 8389533805) (lf 8389533805)) (lf 3440987)) (node (node (lf 221199) (lf 1135007169977778230) (lf 221199) (lf 221199)) (node (lf 8781650092566125297862) (lf 114362497622086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980549845) (lf 1044956071775240242) (lf 16980549845) (lf 16980549845)) (lf 12886237208)) (node (node (lf 31339370061863) (lf 1004396184787566604) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430036119) (lf 882782497342259212) (lf 14430036119) (lf 14430036119)) (node (lf 1056887) (lf 134155184242804) (lf 1056887) (lf 1056887)) (lf 12886237256))))))
set_option maxRecDepth 524288 in
private def p23775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6423241878cee061a339c679030d19463398186800f1944003464d8c9a001a323c647000d3b6601e83eb1c510ac617882b085670bc415942b585e20ad220ac44708290fce22483f287eb11241fa437188960dc21d1c30f0745114e222845288ab111422a4eb785f23ada74ec1c31d390c9e18883269d4707147514e9785f23a5a76bc49f19a93b560d8845880df13bc0374e6d862a39b2737c3151cdd39c62ab8e709cbb0c5472e41d1892a074272fc3151cbd0cce18583328e770bf439d4ed38076389270ec4351c3938ae01e8e2a84870bf4121438788a20e1a213c44d084d0c861888320863f0c4418f435d862a0d721abc31506ad0d5618a8354870311441c0437f88a20dfa1c2c45107090a6e17d829a853f0bec14f43b7862e0eda160c2f905810afe17c82be83e7070c0f941ef838607ba0fac1c303e90efe18b83be87730c5c1dc41ed838607b219ec3130679100e227840285330bec14c429d85f60a72138c1c704e108960e2822486770c4c19d433786260cda19cc31306710d6618a835886b70c541ad43bd862e0ef2180c2f706010bfe17b82fe885f1134217442b889a10aa214c44d085110b6226842c9b370c546cd42e5836a0b92720c2fb1c810c8e01d8322864b00f41924ed182463b3e38586658e7e199202ec241015e02a402e46758cea061a766c02f06391ab639f86ac809f013c0d14ecb8a2614ba764c56b063a1b3439a4ec7836a0c0a762c6610e693b0e05780ad00450c76184831c9d8322dc4b282a112210eee18b83ba9d7f0bf4054873a9d7b04a40a64ebb814a068a75cceab03561c4c0a686718d8a19c275bc5cf058133a66748cd088b7111422d4eb5896a138a759c50f0a1a1212758c1ab1d5f111431a84570b4e3ab6385873d8e7e1cf2755c4450356115a754cea911460a944844ea9854e0a8c4574ea7812205d261cc35f06ca30e21ddc55707753a8675088c09d4b18ec2fb4d559a7a319c1e28d54877703a41dd4ea3862a13e424242c385f20b0a349c6c30d253a8648e82a112e53a7e008801900b9102622784089d3b012c0f94e9b897a12e4314425f8382097a74cc24d12a13a5e2e782c299d331541e28ce89d2b0c5c1dd4e93806a018a748c29f022a018a747c31309660cea746c1c3096a07ba162c2f905893a2e17c85cf05893a260d98091019d091e17e82469d0f0bdc0da82fe899f12342674c49848630d628d8517090930ae61a8c2b06be3122742c62f0bcd085e1b08dce80df06fc03782168d9b1c143664e8381aa00b41e38e3b0ddf197c07a46618e0a19820e7c49903761bbc37587250e861a0439881cf054e15aa3a3c4bf0e8d3a060d8809b0cb31c343958659017908e628382f5049a026c11c4e7f8152033a172c2e51cfb18f41814459888a18dc22c4e7b836e0c0a2fec091011a17f402780229cf3125427681bf00d6074410a868d0cf539de2e486390c5139d603782148d431d0c3504e739ce6126424a8dd29ce733542488cd69ce303a41df428f85e60a3a737c07706ad39b609a813106ad39ae2278117004604bc0d146958ea61a52734c44508b2052c733c7090cdb1d2c33645c98b96172424241f1838607c272fc07706b11d1e0e187469a87353c1af8d42860b0bdc32083049bcb30cc6e38e5f1b7130ce619836106be3102619cde506ca30ca732c2f70609398e2e684350bf1398609584169cbf0d8c1af8c288707114405883829cbb01dc1ad4e5b987a37f41b28dc28e1f1c443874e59807203640114177889a0be42ec862882eb05d40c481769caf0f2406980f69cab123c0e74333895a01141994e5380fa11dc23a8471044a04dc0114e518a2614ca727c0c9012939360dd867b039d392e32486c69c93081c0e641d1837600a40e84e47828603da722c1bb03a11c8639c87209c87178c2b64e418b3a046414e4e3f8192017a71ec3c701aa03da71dc49903a138e60d58e37830e115c33987530e0d38d607b865f8d0216de392865e8b6316c42db86289c6704342c38e31824a16b433387110e8138be28885329c5b06340c582470c420a7a39dc513048d019e179810b0b120a442d686ab0ea61cea032c06700120192709c5b50b7a18a229bc3151c2514c629886130a6d384e27c808106b1036606d80d903450e0e28e8382848b0bf4122471f88a214741c345fd82aa057404681a301b21c7a2fdc5fb0c1e17f238fc1c3012a008c0aa815d1c251b7e22883828da31d0c36f46498c921b42192c31106491a363a1868c8c9f193c377464b8c961c7a352c64f0d491b4e32586d29c570c441f283208d131a243a286a287db1d14344432589420c92191c311093e0c8a192c3ed0649090617e82409c530c441924e2797fe127c60346878e861a1a712c3110645388e3868e218e56196208bc113022e008a70fc1150222008a181c2f7060538762e6813508551d1e02b81f28cab1adc3a987468ca7141c31b8447013606c422c87070e1a195432986fb0cb21ca420b80bb06c6149a6d9c05900b6008a6d7c18b032605ca6cccd8d06c236626cdc131026a0d6a6c8c6150c260c4c18a83869b1336446cd83651b1136461b183611b2136ae18a83111b5e36cc1b28daa9b5f0d8c1b08dae9c3706340ca8172839b06ec0e64e198c2e183c09982c29c2f204c3b2824d0f9138560278e1380a6068a193c03b064d) (q (ReplayFast.packedGroup 6 0xa944b84fcd86462b027e5cabf157a2b5c30f861705f60bdc56985f70bc625d415088c29db30d9476c8ac09f930be417e84e909d608940408ac29f8f0c94560465f81ea197c3824fc5805a03d432f81cc9f870cfc25484ce9f83151406b83a09f7f12841f1831e9f7b0c7c5604fbb9c8a3ee62b58fb78e321a027dac0371c493ece29f856a9f630bec17e8faf809607b271dc3891c753eb617885c50e2d3ea6239833b1f513eae0e281c304853ea61d984028aab18fc26e852e8aa315542a84fa78b8a17a27abc0231d863d5a7d2c02d0391194e12686529f47021c0d4814e9f4312847694f9f848a091c10e81e509093cee0518f3a9f3b193c2324f9b8c2218842974f618c623d82053c0a5014e008a7ccc1290b8a0aca7cbc3491bc13e560d8845a9f2706dc18243f3821a161c1f94f9185923c8414886ad0d753e3e34286789f1b09642ad82809cd339a42f54671859219c27c5c2dd02613e1e0d78f869f13171473a4f8788b60a44358c6b10e253e1670f802304ca0a72134c2690585396603a81c51cb125fe0db8f84919f06ac0958ee880cf279c467897f00ce27427bec2a51ef91d562e2875485230a94085858905213e1616e82fe80cf130c0334f838232100a7c0c1af02493dfe2c385a89efb042c7b74ded85ba08c210bcc2b042e36ec1b28dec9ef7039c07181a29ef30e9c2064f77806e018a7bac38707153dce07f816e9ee3002c00980629edf18d478cc1af1e3139f61708e7c9edb183c2994e8b8a3a02c41c244e785b63a2a272c4e508ce139a7b5ce23017538de222810d1c6d3d7628e8f5c9ed306ac7164f67824a199c3574f65806a017a7b1c11105311ba6374870c9ec3116c73485e692bf027404d895e9ceb18c473a4f5f862e0c542144f5d8162091a78ecf1d0dcd3d6e09c81a29ea7399430886131ea519c609485c50ce2053a7acc24f0cb13d5e10d82449eab0bc435b86510566041412c829c9ea70784123819b053d1a9616786a49ea3086476ec0b11db93d3e00386909e9b187c2fc4f4b806a39340114f499cd2116a7a3c03706413c8e336814e9a87350c69a46f98df21c2a73dc0f302951bf637e87088d9f1b3c18e46f78c763942352c74f04320c0c0c4818d1e45193637b870708b504c63218e7a825f04bc0988db282130424083825f0d4a19327a2c2111e3f04a41648f1e9e87042c0924e7d836e39f2372c6fd0dc93d06263865a9d1704cc7454d3b86c234ea79fc5950c513cf61a48f3b8a160dba2a8c5510c513ce60da8f378c860c0a79ac64b0cf93c960998f249e67013402f4f3189ee0892797c70b1e5b1b641a14f2b83523ca67168f0585923c12793ce210e1a11523a7c2190c1e184c16281950e9d3a061268e809e4b0864791c74f0c360b12790c1291e3f171415a46db8db61c3278ec6f907e93c6e0d88f1988b63b3c0924f1780760c8278ac1291e27053c336870908a91b3e34286ce9e23388c22d44178b8e0d2420b4f0f9c3e0a7a786c0a306e13c2e2ec842e9e13023c04580229e0f10bc21683a708813c1609481ab0e1219b4043814e9e0700e404a4f0181521d3e10c82448dbb13fc317812b0b860d242f486dd082d19c62f486710e9d3bfe112822c9dfb08441164efb81523a2277cc04b03e13bde25a81f09deb04d42164ef38a0a0dba778c4bf06793b9e2e184168dbb1b743a645279dce149a381c13f0bb210b2334c6690e053bbe05482449ddb02a476f4eeb893a138a774c14f1cce116a773cee308b53b9672680609dc71c3c3964ee18152086476fc51304893b7628e82449db712d474e4ec98966138a754c2111d43020c1164e91893e0c7a32dc0bd0cb614a2365c64f0d953a0e2e184149ceb116c2f48e698e361c22730c6cd0ced395e38b87069cab06d47324e4d808e01240d14e49800e19da397c1870c19196e32d872e9c7714441c24e39892e3b2265ac5c30e6532be6578497196938b6318845a98c30f0c6304c498d7a18c4387845a8eab0ad435fc6bf0e2517f601c85fc8ea7125c7264751888a38e23a5c2fb1d211d2617e8c488e8b06ac73444578c6a115a3a1c4991c85019e1528066842f0d8c10b473f9d523a8239cc1bb1d0513be2778e748e67111c730472b831e38b2394c02d1c751c4624c8e448e0b06ec72a4701805e395a362c48f1c9109760e0825c839306ec0e44215837e08521a7c30d069d0cc6185833085230bcc14841df837a077a0edc1bd03b507760de81dc83b306f40ec423b85ea08ea0e5c1bb039509860e0826087430c3c1d0433586160cd21cec30f07390e9618783a4873f0c3c1cf4417888e105a1b7c44b06dd19ce36286728d7f1b1435f46b18d8a1ac2334c6c50cd1196e362865a830f1c440c3466f8e2219ba36ec7110e011b0e38886dc8ccf1c4433346858d861a12354c6c30d51001e38280068de31c1437847258e561ca2374c72b0dd11b6e39586da8deb1cfc37a46f98e7e1be236cc73f0db11c6e3a587488dfb1d2c37e46e18e961b8235cc74b0d711c5e3a987168ca31d4c32846fb8ea61bea37bc7530ded1b8e3a986e28d6f1d4c35b46ab8ea61aaa38cc7250e651b0639286c08d6b1c9435a469b8e721a6a359c7450d651a663a286988e2b1d0c38a46478e86191a375c7430dd518363aa860c8e2f1d4430644658e2e119238ac71508c919e638d84648cef) (ReplayFast.packedGroup 6 0x9c400d80dd044a28fc53f802f037e13b4730831c83db0be417d82fd03da07bc00a8ac689f700c40dd833f09520c240e687530d0619f4366864b063a3f0c266855f09f61c521cdc65f1faa2e4c0258fe305f60bf40f681f503ee12941cd8a8d16de072c33e864b099a3f6e2918afa87370be417d82fd03ea11cc13880dd03da07dc5208abd1fca0e6c5488b831fb629527f2caad179a29cc7edc0310e0a0f14367439b85f20bec17e81f508e609c406e801b094a11c40f681f714820e6c54e8a3f078a00bc18e86c90c9613342918a8087370c240dd80310e0a19ec341867d0c921b34325835f063a133457f84fb06b23f6c38a836b07360cc27f1cabd05f60bf458a8b1915062ca4018804b03da07dc38281f7095219f432584cd0a462bd25c9c2f905f60bf45c98b75162a15341388275003600540fa84711fc308941154b93957a0cfc5488b1917262e341af827515fe3f7e7e6822a9fab0be417d8b6d15522fac5f38b25006229042a6827104ee2f2400680d1003629bc1e28e450d06198407b8365028628c404a80c91769197e32f8ad716d92dee03a822495af2f9c31386170a5e0d945188bb50e4303241ca465f85f60bf47ea8fc715ae2dd45b78fb1009607dc57d8b2b03ea148c233847108e6072c33d867f0cfa1a84390864b099616845bd83c107a60f9c5b08a4f0a8a035c016865f054a097a5bdcb6f0b0617747ef850109da2b7a56bcabd05f60bf40188ad717da2e347d8804b067e07dc0fa846708e211cc38286830cfa1b34325831d1f860f042d085831fbe2dec2fa822a9fbf0be417e822505d201d41184b7b8c3e185c17485f895af00c47e38abd06be2bfc7e68b7b09da3ec456c852315c60cfc0fb8ad71c892dee1af8aff1fb214e42a28fde95ff00c47e38abd16f63ec419f81f715fd3f7e7ed8fdd83ee3ec27edc0311f8e2af417d82fd009607d42338471039a19fc33e87210c963f6c2918b0306ca2c1c1f48a009fb713342658501067e16842ee8b9317060f4c2c14fd980620c247e381c10cf21a147d881f70e093f1e17d82fd094a3f1a7eacabd05f60bf45468a9115622ab419f8fb1009612a40fb8a8103ea148c23984cd0e3a3f547ebc35f15253f5618481c11f9a29fc27687150a8a2a7417d82fd06ca2a8c4f983d9083201dc1de835b002a3f4e23881f49f9b0be417e8fcb89f202041124aff839a19f457f864b0a4613327e4c09f1f6a0bf417d84671f8f012c0fa4fbd8cf6072a56bcf3509992b4e2768714959f07d40048e24959711c41ac4ac788e609c2561c0d50a7a0e82329c12d0b8e194a560c44b0146061a32fc0d30cbd2afe1d186f10d052af617d82fd157712fc02b81f49573017c009809494fb1a1472249f7807a0fac19049e98b42103a40cc577081d20161b985368e7312a4198456782d2040a1f4c4191cb90c9e1fb82ef809a0cf2151c3df08810a260268e3e84b70bec17e82f702a324d415288aa813f2af453e809f159e0824313861705ee054455c825b0a5e246a12dc52315a50546107809f94fa027c24a8ad281430fa418f409f94fa05440168e450d061a04360828915ae127412d809f0e72028416582e9157d02861e0814301422afc0a489f715960c9c5698ac106be0f145618ac7083210ea050c5f51595027e33082a314fa00b40dd89e905f20bbc17d82fd05ee03d407b81a7014226c44c1894912d220142bb8129021626bc04f82908143198453e802d054603dc07a81a7037627a417c82ef05f60bf417b857b0afe271440c898b12ea254c14881290216027e35781870142027c003425b85122b5c53e8151005a391434186610546177439c80f70ace096c1ef8aca84b70be417d82f7130625a4164825b157e09d455d473982a20a2439c8ad69db316ec55bc54b0b051ce61e0849d0b76160c2a58ac7078a3ef22b3c28915ae29f40a8802d1c8a1a0c330867b0d420a8c17b80f501ee2b2c2b389f702922afc13a8abd1576097c15285bb07be26ba2b3c3df0106069c4f482f905de0bec17e82f7130625244b482c90252042c55f814f044e19ac55b8ab9046e1942144c28915950a8e06a80d3158e290455d42898ab629f40a8802d1c8a1a0438c80ed157a09fc1448a41158e0f1c39c856b0ace0a9c15189f694830be417d85a381d2155c138456795a60d945608509893e3ed2151c55b02a203b4141816d15a62ae453e8151005a39142ad80ed04fe0a241918ac10cfe1a6c15184ff04ae02cc1af8ac3055f01dc156c03301290a8e53e802d1c8a1a0438c856d07923f32144c2f905f614e429e827101d22b1a0a8ca7d13d20be417782fb05fa0bdc5208fc7058e09e41398abd15ae2aec24c853f15a63f2417482e70a1227dc1138ab9156e08140e586810e32168c40c898b12ea254c47a8567055a0abc14482a30cd605422d1ca7d14823f1c13c8ad709322af428489f7157208140e5867f0d3600e41738ad309fe095c059809500ee2b0c1af8fcc8a13290476c8ad2854712640dd85a305461c5c0e585091f1d3f1e7e38abb05f20bec06e82710a7229f413b8ad709322af455f861f0c2e0bdc56985f70bc625d47e586810e32159c15288c29f9729f456b84991f96072a7e4c4ed1f922ada7e3cad304b20be417e827d046208ac03a822509f22b0c1af8fc69db30d945658ac1093e3b627e8c9c11f9f))) (q (ReplayFast.packedGroup 6 0x290453c83c1078a0f245e98bc3093a15342c185f5179a0d7c7ef8b9694f329e42ad871115c70b9c1414a7984b629be0188b4114c70734341866101ee29360a1871180662ae2360c00d0036025212dc25b013d0b2e5378a4b0e220a0c04f81fb0062073434086c105f20bec2a68271001a006c2dd8a4d093a02540c78197028605c416583df0bba160a388ca4104ea027c0fd8a63006229e41e1853d039a1a0433f87190d3615b4523809f03f6027c1138a4514e608d427f825283b300040ec453b8cd207b4597853b0e21295e27f82548e23027c0fd80b30062073433f869b148e1c445228fcd14ae0d7c539453b813e2cbc0fd8669006207b40e686830d02198438c8b450a762b8a5a0c0d117252b8e571854d1fdd2b8e0648033013e074c17c82fb04e20054031820f1fde16ec520819d0c4612745a084b315c52d06313861716812d4615282b30592258229dc0c90792156c520828316a214ec07a80d5175114ee1e4811f0a752d465208e3d175114ee1638a41056615ac29e8ba88567096417c82fb05ee0a944b08129029e19ac35b82b31f3214ec2b64b45813e00c40fd81cd0d021c6433d86eb1482289406a83c5168a28e429e83a10ad60fc42d0840c968b09d41184b2f941203245984b0f961e0732505cb0f160519a60f6828916da283c5278a0b0cd12c660fc8afa961f14f41e380d50cf61a0c34086eb0cc21c641d08e3d01ea15ac2b681a70c5a38ca505c0c916b519a60168a4116c2035404f82f905f62bec0fc81cd0d061a0433087190d8219a456f822700ea29545a28b6f08d211e4138800d0e862dd450585dd012a050c07b83c11db1282e5a882ca8e870f1c29e8e428cd3027c57d81f9005a29045b081cd0d021c6434186610cf61bac06a82110cd20f1c29e8e3d0ada0e8c0a185dd082210fc5b3466996ea09d411541ed85122af423c827303da19a45074711846a0942334ca55045507b604f803103da1cdc34281cd04b707e40fd8af883db09cc55e853904ee29040f68a251472282c1e18743146507b655e846b08f211cc06e827704b2071c01c86690b4229540f6825b16322ba212dc5a1007200c423f846b08e6027c0de87110cf61a34587823504b613bc59d8b39165e138c0b480771b66025212dc09f046a096a587c03916322c1a0f6c031013e2fac0f68af303f6073433f869b09be14845878b83846a094a52ac2f905fa2dea334ca4104ee03743348abd0a7215ac5f08039163119a601c83c11f920f0401c83c30ace2f0a144ca41013e07f47ed8031051209dc55e85390e0a1a0438c866914a929761e1856a94ab289451c8a55141119a626086170c4616fc04f81d3041e19a252ac3c3144316942b5466985f60bdc03280c90e7e2cc2144cfdb013e130452081d305f20bec3348a6313da0a241e18a790a9a09c400680151fda2972144c0330062027c0fe87050d061b3418e833f14ba0a2452a46699fb600c4184809f095607f452081bd0e0a19ec34186810cc21b3438c8bed07920c7419f8a210cd22ea45c1873380660a22334c6eb01aa14f471e80f50e2a0e841d1856b0ada069c086834b0b861ccc2d2866902492886375809f037a28945108a1501aa14f4026871507420e8c1f8834b06720dcc50c4bed813e13040e982f905f62fb451c854d04e2003400a8fe897db00c404f81fd0e0a1a0c3308bed1fe20be417d82fd00ea089423c8271002a00342608fea9fe3290417c82fb15ce2bcc06a83c50a9a03dc1388143001a006c04a80c915c92fb6018809f03fa2fb43824fed8192083c0304bed813e12ac26082f905f62fb47f682709fdf03245de4fed802a00347f5c09f03a63fa6107806297db14e42a68309013e06f433d871509da2fb27edcb6f1fb6027c0fe84c103a6189c30b82f70a5e083c48d4fe78166017a7f2c23515f527ee4fd8fcd1431133625484cc9fc7012c7b24fdd849a22aa7ecc54b1d292d0629984de83db2d0413b8b12813f027c17d82fd03da08347464fd587ce2bfa7e4c10302d22f827e3c965054a268276cc5bb0b05398623c82249c7f12545b74be78b76137a5c9c0d517252ed61ef840e97270be417d8a4104e215345e94b8d84f609fc24e85f51db12d4e06980d51506290454e4b518286025258cc16907c2040a57fc5bb081d07b67e481ed15fe123c2468a8c95ff2db424d8aa883db3f240f6809e95c7100c2064ad7806638fa563c7370d0a072a55ec2f905f628c606e82708ea709344a4440b87e2102a367c279156113ee20c83b6873700c427d81cc83db0e6c0f68b6d151a2dbc55e8b5309523ec40fb8afb1656148c32fc5a5039607be79a84ca83db0e6c55e81ed0a7e2b5c0f78a91157a2e341af8fd915fe13b47e68ae283df2b5c0f78aad00623ec40fb8b3d039a169427dc67d0c963f0a0f7cad7067e07bc2ad86270c2e188c2978a81151216fc29185a513a507be7ee84fa83db0e6c0f78aa917ce2c940188a4103da2f240fb853d07860734340871906ca1d0c1af8a3116a22ed45eb8b9f0066032403b816d012907be1848abd03de2a4458c8b8d037600c452081ed170607dc29e83c3039a19ec34087190ada3f1c27ec4fd0e2907be19f8fe3148207b40fb81ef155a2f3401883c30abf1b3c0e641ef83da07dc520833f09520c2417c82fb05fa13ec54e853d0786012c0fa847108e6) (q (ReplayFast.packedGroup 6 0xfb433e41d584a203d40ed81ed03b20a040ea83df16990756018849b1c8a1a0c330867b0d0a0a240ea83df14d107562bf86a106120f0417e82f701a603dc1ef83d317861514130825f05560b2457481d512a507660f681db04a203d413f849b0062084c113825b14920764522425b84ba096c144c3df1641097624d8b4084b7034c04f867b0d420974143825b04bd09761ef8b3884b715141e983df1785084e04f8a0313da2824069828703f6073433d86a104be15141e98a2483db076c12880f5013e2c54527825b013e2c64069802d051a2dd40e480d30cf61a8412f854516c20f645b341db84a203d404f828904262c545078a4f044e00b40698adf04ba07b47f281da851b126429f81cd04be1a8433d41ed9632027a0edc1ed0cf6073422f845d04be1a240ed41ed8d0e1a840f6425d81ea2c5404f825b850e2caa109c28904a203d412d89ed01ea280c23282131412027c17d82f7050e25a2109c0d3093600c41e283c9144a28ac51c854b1412027c14381fb039a19ec34386a10da2097c12e846308c2076c0ef8213007e011450a83f706720edc1b5841108320d3c50c425b813e074c313861705fa089c146825b14922b6c1e28b1f16422c4c5c68b2915ea07ec592852f0bc1096e14685650ace07641e283c904b62f845eb8bc3093a152c2dd82e90b05096e2b2849b0062096c0e6867b0d4209fc1e2809f03a60bec17e85f50cd208d433b8b3b041e0a1c47f467787920f14069809f093a2e345978b350b060a1c29c825e8cd32c2c5c68b0283b3126c018809f1c8a292c5398a470cf60a1c0fd84ed046a1a3434381d90429159e04f81fd0982159c3138617098214bc04f81d305fa2cf457c85e1841e08d429189068acf027c0e982fb05ee0a1c10789088acb089c04f81d30c4e185c17d8a45078a2b9c5748b8d15ba2bb45778ad90a5e083c14381fb0a46242a146c227093600c404f856715b62914069828d03fa0734341866101ee050c3348ae4851b089c56d80d3093600c4163809f1c8a2bbc33d86830d021a84330871901ee2ba4146856515e50a3629f825f04c215b42b58287051a3c842f085ad0e7a1aea2b3c56704fd19a606487108a9b035c2a645b7893600c472245678aca027c17d82fd16422ce41438939046a2c1a2b2c16d0bea11022a6c545074514ee560860c88cb27ec0ebc35f1465075604f81bd05f20bf40eb81d50cf2191c274806904490a2607a827a84a303d45468a8913e609441448465153a0f141e186cf147d119614483c11506027c14381d305f60bf429d8aa3171a2aa411384648a770f0401c81670a03037c08142898a020f04541809f050e0be417d82f7151609ec13e853b153a037c2a583bd0a9a0a2453f454d8072187c0cb8fcd0ace10b229dc09f050e151406b825f0d461acc54081ff055114062d08a83013e0a1c17c82fb05ee14044b0853b12ea158c558827915160b24551816911c114ee5568a8305d22a2c1558a7f1f9a3f5a280c3c1147e0f141e48a9d15622a8c28085f504f514062a58a83013e0a1c0e982fb05fa160c5c6846915522954232c20314fe2a04107823511fd0a26155896084a32a0c04f828705f60bdc4b48251147e0f845514251950627cc1288289152d0ace2598326851327cc04f82870066034c02f8033013e2a040ff802f007e004c0268a91095a077c3458661051109460648a9683db076c230825e81eb29040f68a8d153a03d4558827704ea28fc54583c504a229fc1598a81013e0be417e82f7046a24ec4a488d9059215fc4a942b384a229fc0c7819702e2027c17e82f7150208d41ef8948851303dc0a18e4e81eb07b454680f514fe09467e6850081eb07b455681ed14822a7429e828913e62a341e18251157a28fc17c82fb04e20034068801b002a11942b6856b005e027c3a18a8b154605b45448095150207fc05982350a7616dc07b80f5034e0aca29dc69d14ad1406549835f155911961e1853d0612027c0de87310e321a3437583a107460fc420884651cba2a4c29d84ee88cb027c0de84e908e2119419e84ad15210946556847914aa29fc5208a9d078614f404f84ed04a200145a98a3f04e62a2c2f1856d0e621a3429d821484a311e452a8a7f09da11ac2398a41153a0f0c29e8251147e09cc54585e30a9a1402128c47914822a741e1853d0aca1cd4128856c8acb14f4334425188f2295453f8a41153a027c2f18a8b154605b45448a81046a159401982508acb295453f84ed0a7a01a410a86690d21094604f8a5514fe08d40ff853d012a19a4059869f04a11406184809f037a1c8c39a86770a02159425585210b42137c5544669878a153637883a308220d7c72e8a928a7708d454042cb8d0e0772144c1ed151a124c55641ed83da126c71f41ed85f20bec14481ed0cd214ec1658a010a9a28e2500c66903da0a2429d82cb13da290451283c501aa00c417c82fb05ee14f450081cd161e1a0c34086610e3203d407b856b0ada069c5a84a01813e07e450042cb9482027c1658a0b1792298c0fc8b0a94c70f1406a8a628a9b15341388a6f801a005402f4a0b94f21684505825b14822cbc5374a638062298a505c03114820be417d83c91416073434186810cc21c642b5853904e2034472386c0941700c404f81bd03f207ec5058728968300c412d81cc965f0f142dd8bd294f3) (ReplayFast.packedGroup 6 0x1154806cecf0241402e2918368a01304cc34e50078072040a2f5c4590e121c6c31b84ff177216942f54fff8c2618847ff4f53838e0c5c2ab84848e573d4c0f0872aa00b0b84180500384ce0a72800c03300c53ffe2b885be8bff0ea420745af838a070c5e445ab8b5e17fc2d54ff99ff2254a7fec63108a53f967f285309ff71ba45a046e5882e1b945a04af582162bd278ec0a3021e3c727fcc9510ac625227fbc1d3041d3fd620289149e3b0cac2c58f1c9fe70f3c2174fed881a3fb42074ff18c6206bc5874d939b3e364c19f8d8a9fdf03545484feb87a2100a684cfeb1a113fb61d3825a9a1333940fc8d089fd7081c1008ca69fd30c6c1b44ef5886a3bd27f2c51107193f7e1c685309e4f3c9c05b4fdb84c639027a4c42f079e110268ec2df1e71343668e82351a191a9e0d3862d1e921a9a7ebc08718793f2633281249f7b09c413f4fb7987e1694621472789861c9a78ecf1d06e1300609b8c0105852b6656c8ce49f5316947b74f9f835e2ee27ccc1e1041d2b4e5698dc895b32b646664f8782160a3a7c1c6351f0d3dfe2618bb89ef326f4393896e9edb162415285ac977318dc5dc845a9b1303940d14c2181563082613c6371e31308603980770f1638d41c04c1f9b12309c60f835f18413dae7bc840e9eb712b419a4f57827e04dc1de4f3d87ba38ac1e88c9501aa381a792c2351a153c8608c829e8e5b1cb43484ef187a20c8276cc03103991cb63438fbc85970b2c33d46c38d861cb20eccd8b1db200c40ec4ee38362388e22d8e23016d3b6667f8d930d2312b43484c4d9be231341b08dd09da31a6433e81cc9d9b1bec20b425d8c36184c12e41539ed2399c0a940af867602bc1204ec587e21032756c40f081a0f3c2014e9781ca09fa747c1371b6539c615b827e9953082c0ff8ca89cd336842918d9e9c9f0a9c45f4e4780a607ca721c3dd064138fe01b805e99c33354604836119c138ee024840297a72f4c6774e3780ae07c271ac05507fe0cf2719c5231b8d387664785231919380e13a84a29bb31624085872e9b6318d46d6c1af08b533466688ce699b30f7478b4cd18a4633925c8c00b1721332e79686e6986b184c310857909b616fa36dc6db08b5300607081a297ff06dc7324bed8b8e395a5f5c3750a6d1cd639a845a97af16242d64bd399a20d7c66e47358e16162439a4bcd809a3a3a393c6330b1214942d6873d0e4d2f26054824097731c343928524972f2e5c665836317fd2e5e1b2835f18012e4e666836518052e46009805e971b374c6f98361189d2e060d9816e96db013419d45fd838617f20e8c02903a12d867d58f5696a730d47cf4a218c363db2248c1af1c6d122e2458a20829300a40a443ed89220fb21cdc48d07352d460d68f42956306c45584b4d805207325a2c02d03992a5e2468a969683028c79e4b3d85ae3c9220bc12d082d115e2228456963f083458f4adb822a2b6a277c2c91f3106fe0df84ee8e5306ec3944b3b815638ea59ac44d1c392cbe0c48195019d2ca603584ed04292c9620c835a963f12742dd8eb4963312bc2588628851f16241474b138432150a587c45b0dd20dc2585c63709fe39a47b44b0380360034065816301292bd61508f8095e7188430d85591d652bbe23a846d09bd2bb602a833895cf00540898fa895cb12dc19d4add80a2068a56dc1e7053d2b6619f8cd895a7376419f8e0283bb12ac0ee478b88a202ac0d147898f121e2c2424ac19b5a0d7c6d84abd8a2a1212558c24d01363dac76a4aad80fe10741ad4aa9889a3d6a0a6c1ab02992a8e0d5814e953b18d47bf464d8a7e097a1f9c635035e19341f94a97867e3b32549c24f01792a460168e35039928e62288a3895172a2c227840707be2daa545c3e3140d10f60b785f708792a0e1b28b9094ff00cc03a8e4e94fb0f1c2b54a799f6e07322afc0310abd29ce1f0843a94db06fc2448ad2949f14f42b54a49949223fc75046c580521b12524ca49149e29a61f08a0694c705ac21d4a5b867e27b45c04a578b423f0a527ca5b06c629da524ca4914d9292e025806294932e7450383e506c22daa523c44f081929161048704947f281c227857b081928e6064838c94672ee4515c6250c2a1144297838a944b0d5450ac4691f69282e22783dd080d28261e08a07889e101a501c5bf081928060d7863508b63ab42d649fb821a06bc3188ed108b527ce1538e3293db113c22886b2863f0f7418f493987a20c7a483c44f089a11441ab8355003611e41df48ff889a114404084f906b91d0e17585f68e6b1cf42d64731889e113436747239d8a15b2294c45b1dc614a2378c23503b91bbe227844d01a203540698a29140e155c1df46d182de10ea367c3171ce11ace02683388d4f18c42f545438bb204fc16242618a86171413046a38386083a34fc0571de11a7616a8e968d2301140ee468b94fa1bca32ec6eb0cb915362a686f10d4d1a262e684268293052471a8e448cf313e41ad467785da08c2334c52304aa1786119857d845a08c416882248acf103c22e863f0c51159621c81350881119621c844108c704d4217445d881e164420343ed8e86052439a86611c7907660ec81cc869f06ec37986850e51074637781d085131864308825d8afa17da12dc59d1f05087e234846706e60cec109c01306b107b610f813b057d076e0fc81cc83b3)))) (q (q (ReplayFast.packedGroup 6 0x14dc6cb41a5834a14ec288850d0a1e147c45346b5867e133228fc1a50a761444286850f115e0334062853b08da22c44b986b50c4e18940d182b90a3d229e45388af9ea61032453c4d90a6114ee0d288a700b226dc3098bff041e1364295853b0a222b944b3902512e60b1c16888b3113e04a445e863520aa116c384866d029e020c81d88ae92e708c404580c701823002453c61317fe229a458c0c90459229e29d88b70a7622f40d2853b12ce18d482a845b0e161c1c36c873d0dc6229c2988967019222c44b5c2e9046122c682a863508b61c1c35b8231045a084416888b3113e3c7c46148a78a2213042958bd7068a368445388b106be3cea4b3c61317fe230229dc61317fe01644db81a50a222b9402d850312e614ec15288e112de259449a89670fae1f640d386352046083c4b5852b09b21d540458ae68a7706944b98c252076265c2988511184a03341188503045a0ba4168851f020a3dbc29d8c2b8c5a26fa613c2c70461309661287d91efa203a612c0c90a621364288808b00b22b9402d840d0eaa1f5c7be880c92e701644db81a50a22016c281820f0a56136440a8817184a2b9c4b94c2580b226dc107808b102a13642888ae500b6140c3aa8972932f01642888ae50a561364457d01f20811d5608b903e83db0b4413181ec8e6b15cc133827c8db7189c31280e11b1106963098bff1d2e06942f5c2e70461146628c8da68a3f189c312904d05523aea28ccc2506ca363a158c13b1d1d0aa603e904c84773bf411d41a59d2e40ec0fb861b0c4208b411884f3058e0ba4168904d1f960074052807d0552146428f8fd1056217ac06781a503160a7c801829d041a2af413a84a30166416c82789bb130e095c47881290d323ba433e8ce30d8a37ea2f5cfd10c4e189428180cd0346046482d89bb129e411c4c389c3136a111422d82f50b8a161c72b451f9d2e08c41748519055208b4168904d00fa029400e8fcb09e640ec30d8621117e17ac067818b0db6147c085897120060a741588abd04ea128c8278d9c8a3f416c28f46db8c36142439a840c8bd7416c3138625019a068c082851f9e3226ea28cce97045a13cc28f82b10a320aa411882d1209a01f40528fcb05d2016430d85eb019e0e040d2818b067a3c1c21f86db20ca09d47db8de106c637f236dc5030c42130410686db053e416445e45eb8a3e0aa474b822d04620b44826807d014a0ba416386270c4a140c06681a30bd61d5410786b520ad1d5626087548bd722f482a85eb11851d5628186b520b114ee7b788ef129a26fc4c2896f134a069c17a81290b8a1624225853a8a3f3a5c116823105a24134052851f00fa3f2c17484f300b2189c30d86250c2639a41588b190a120e0419e87359e0e10fc615451f85523a5c116823105a2413403e80a505d2189c3128503019a068c082851f0d6b0464206451f8c66147c45e88b7115e415426187348a3f3dbc8288f7885530aa44e042b1a062147c25c820e855326f474b822d042208c416382e905a21d5482a88f3209a01f4052801d1f9640ec02c81f70562033c0c586db041e334483289b704e60a1470e8fa50d021ad415446db8c6e1884260820d20620a7c1c08fc7065215d636d8342856326f431b88c10c4e1894066838b08b6068c38581050cca403c09089af01da0ac41079057052609fc2c0857515790ac628184c120963e7c13f8259056213fc4cb4755937a415446089c10c6e309c4e2898902fa1d5422d501989fe3dfa74bc0c92032022c02c8e9720c2064c83190658c420a744db820ea0c7071c0728db2a0c3016c04580c920323a5c31380c10c4a031c0d186a3041e387c82b4c01845630040e28db2a0330c4c80c4e978182031c04586270c4a4044577904b08de36cc06c90611d2e068a830c11308193006313861b0c4a08ac600904c875b0eb4217505f89fe39d280cc315203241760558380a0b30a944b790591f3d416e31a89baa0b313fc4ba43ad885a0eb422043b5876a15627e8cfd1117d415e02989b6a0ab06ac0d7889e9f8f3f1c45b505395b63e12828c4ff137d413e220843f07ae10ba826c4f30449412e24e9010a093002c77f5047937606bc45f5045896e0cda6ccc9c311e20b244c345ff8c4217fa615cd99185517fe20185ff062e2af2821c2e90ae63a92820c40d207f188420185ff062e3aca81ec8bd034e23ba81dc1c5045940e631b874482a706ac0a94f79937626742618f78a063189c30d86250c262c6480884690a3d365e6d08d8b06be365a1d7c61b0c4211fc2ac83af0045406623a9018936f189c30d86250c2640c24d3c4f106b125ce4a889a1136e269c78e8972a06f189c312903580e601c40d1405180a20cea819c4c9123540c674d81f48d3b098c34e902f83260a72573c50f0a222db43108eb315ce17fc053818b019d40b600d8102a05718b422d501f8316407a32ac6551f4d2fb62228bed1d5540a609587508e4f0a9439346bf8092046a158c1ab0252116435f82b08bff17fc201502780c600cc06750258f020a943ec4f538c422b6c720811915ca3d4c20150238656116c3748f0ca0430a7414d811503e1407e0cd80cea03b0624181501b81da052a80cc47b0a3d3b3e767845aa02f098c16150158386071c14d47438c36184c3a150138676096a808c4af09bd2af628c8abc84d709ac161500f81e6) (q (ReplayFast.packedGroup 6 0x12fc71b41098216042267cc04d1c7532ce67c81fb19651d2e3a5829f0066407a1bcc37915c93e8e0fe8cf49f3f34c46938365181d3de66d08c2306ca362a7b7c1af20193d6e06485309eab003400a80629ea700dc7214f45819208c2789cd091e253c6e007801700c535560268ae4896f24444cf824b12890dee25b837b16d934f60258d3c9a6f100c0c9842a932f34dc4cb8d549e2732c46a681fd19ed3c1617081309dfb0ba47524e6385d2186c3098e628a4f18dc2934ee984c63ada724c0451c913aee0e2822a92e30a0c4b8827c9d2f123c7084cf1892612346784dd1891e125424d8dd09a7b12e40f84cdb99ce0d7c66d450187aa1402657ccaf0932126c69e4e8f80720f6c2804d379aaa0f1c1e48d369cf714f42b64e63903217da72bc1ab1e2537664dd824b129920662bf88189b4f096c20645738806101a12ec61b0c2617dc12e85731d65366628a8e5d20b91b6e0e386da99a300bc1e48e3895cf155c5734c6584f617d413f4c61892639ca624cd351a7e0cfc6a64c2b83563c52612c40f1fd6103256dd055207927167bd83b89373409440b414d825605324d4c29b0235265e6308c6492e303740814961834e39ea4a5c5770b7d23d610d808b04590eae20783ab08190b1610c813305ae0b12472c21905b208aa459c0830451223e10c82d104550eb609c83ac91133a5c141488385da398a154c6270c4a13cc11282a900f2068a11dc1b1047519be0d58c491e3d069633781a48cab2d041f9c6e908a908ee0438ee8834b0fcc4b586131d32069211bc04503bd06960d288bd110606944df82370a2222244478c2b07e621e42818621035a261447789a505e20b2409485c5089637644b78f5512e106961f9888310f20694461889f1e5622ca0d2d055111e18d41f98237110621e411d823720aa19541f981a50a0623d44724947810e388a47ac62115b61434824805e91cb0bd431a844511ea239447085c50b12395c7ca48f5a0563df478289608cab236432a893a8477111428885030c4226a44c588f512a602747ca82f10252124438389b90d2a194408589751e42074c11d4883834a222c4a5888f046e14440d2905510ae18d429081f711222574432886f04ae220c43e902b05ea1a5c05181290b8a1c1c3a886a11ec21adc4a381070c9a13ba4c4cfcb0459223e4de888f11e627144a58f691e0a26224a5c3f310f1223e0d2888e911b3d54383487985a208c2397c3e1081d08de11b866f87e617aa11bc6131d3208da32acf05205508de1f9896b034a22fc32a88791b4e1cbc6c78d991d1e261c0d288c7035a18b44a782370d7a19bc668472f9b1e3a3c1268da712760fcc61286bd0cde04a41648fa28cab0fcc4b581a510f222440d28655111908de09485c505e2140c31084ef1e3e096411b8e41053a252c08284490b0e1cba32ac3f31b4e08b40d2895d118e265c1088654984b3bf478f4bed8d6e3d124aec865059221f243cc6131d3221e2460c4ff1f4d21e646081a5118e22fc3aa8879058e0b44174895d1b1e3a3c4c3894f0252251c4b8c66b1f4525760d686331d1e363c0438c24928f1aac35b8291046a3c7a32ac4ff10ca21f432a8f1e9183069443c82e911220b4445f88c1118e1d541f9886510fa08b408582a504223c7c7e486ba90f30fcc118475592e221e21f9c1a507e614443aa8fde9113027404d895c87e722240d283f30c26395445747538ea626b2460c1a710c922260d2871087e7184c74c83f2910f06c422b43f387e6144444381b1118218d4041845b0e1a38840d880b7013a026c4a34887834a1d544438093011a1d9444448878eaa0fcc46081a50372144431a8ebb0066369c04a9037023221bc432888310ae221c43e82f5014604a424843f387e6184c74c43f391821d540d283f30d4622fc0d78e170106189c3128621041e3aec0199053011a01cc03881b908ae068c38587090e1a041414986650cda388409080b701da05fc747827b058e3e8a1f9c755034a385c1f98093011a2226351862120a63aea1f9c1a5117e23043aa81b90c423aec56d86a31c2e18d430d85031b4e1b04019802300ee01cc81b81191296161c432886f10fa0bd41f98bed072e10bc4444ebb841e012c4db495f8e36179236dc6db0045013e313862520ae013c0fa48c18c263a6446081a50c263a644638511010606bc78d8815102e257c75d89c50c62388a78dc1a50c263a644474ebb8c36410c6008eb295cf03a41de497195ce25c23aac6130eaa3a6616e83009d2f0b447de4e8f91e2387612688d8984b093461286711275369e30d862105a2365e131902f0585363e4e1824d12a533460948fa2984b09344b34c0185d20972587c0451eb525ce019805e8eab1d542068621041a3c823aac1a50eaa231c45f8973161e3f3a4b9c1a5115e22fc463808312e630023aac40d095e13642888b9100662db402f8019002e1d52600c1a5118e22fc4578f7d10f12f5e4478857054a21e2587c2a510f22b9e1268934936b18c458749978c6622324b9c6351e36060477148a7914e267a4b3c4ff12a5252e4a58886915f22bc445494b929609344da48af915e26ea463c88f1d32270245fc8bf1fba215a457c24d129922b642c88c7049a22b2453c24d128906960d2853b812217aa28fc2e70451143e17380f902dd07666c58cff1982126c0ec82351a2e) (ReplayFast.packedGroup 6 0x35846b386790836358c1ba836b095a01bc58b8d21196e07e4790867b0c920cd41f88e1308191a4e18583651ac60d8c6b083730d1d102e1b2830b1ad229b4205407b80f60ddc1ab440b86160d9467d8d6300de2c5c6b383631ac22e7420d8bc71c260d941858d6706c6358467d8b9d08362afc5b78d630d1e0dac1b983771abe12b4022840b066a1b5c34986850e7613940fb8f21196d1cee185836519f6359c1b18d610e76348458a8d111f960b0c16b82d908811a3e1b2830b1ac60d8c6b0853707160e3468885210166348411a8b150d1e1a6412a81f9196d2f1e295837507152ece239846b09bd2e76185836506c6358433c8d1117130d941858d21196e08d473c4a6d86ca0c2c5368d6896df10740ac843a96d72fac1164abf86ca0c2c1f08d6694db00d4025820d00c50c2e1858f471c560f74635421f843e0dcc712800900162b2c19d430b86c63d1c55f800b061638941ee8b6b1aed0c2e7a383dd1e8e0c2c1f18d8086172afc1b18d710102344c1858f471f6a127c65c8d7f0e5212a433d8a6d0a7a2dba5bac37306752afe50a8f4707ba2afc7a38b6f87a235ea55fcf4707820e5c06a8f5307c62afa5b5cd71043e35b255fc3631ae232e46c08d7b06b614f43948411157d2d9e2a58b5b88320ef25abc49d093e35aa37ec14f0cd62fb4115414f82520b240a744158356116437e8414969f002c0198efe96570c6c22d870b0e121b64370900b06892c8e48f824f11212c5611a8b289627113c79f4b0988e611ac2714afb85c63cda575c3890a6d2b7e2a88270954f08741154179810608c206fc2d1162502fe01a80de817302e40bc80be951b0bcc085867294ff064c16146418c823a62465c2dd13d2232c524c641060128be321830084d7174c13548c18c5e2302507ca0f1885097e06b825e944b123c0e54a0f9b920d947024a0989aa136c24249eb8c320b0a4d4c47708de137a4c9c36519cd1ae64d481a28d5f119c19e456d88e211a426f444385f604446c4832d8b260a720a4c49f1d910516759852e80df05245b78a8d092a0514115832d03aa03d458a8adf09da2bec037809f16560a1c0e5867b04f21a343508b75042a0014326432d828a3a820dec3731799052657d809f03f22a320a2c145141e0bf417c8fcb16ae0d8c5b74145810607545b38b5b02d229fa037c09f046a2b7a036c5bb1dd5010e2858f1c800f001c5534041837a3922003c00708a20e2c5d94007a11601045b58323000d0106003844d08a239bc5ce835f17bd001e51780071cf62daa003c0070a122c22003c44d08a242445b58007144a2e72003d09116d6001c24c8fbf17c9001e517909116d627b45c48a4914123efc5f2908f0052073434087190d06198433d86eb0d1a01b418581bb13d6110c228908d000e05247e280f70ada3eec022804300822d3c0d381450ca219d40c387070d721abc8158291051a2c8c277873100de2f1c57583a1056e0cb44c95091945e39ee1b28bde94f3126453c8e7aa11b0354069908c961328cc1038b08a11f14fc29e908d96461cc45e3508b8c4a1854297508981aa0f1c1d1c53d07450b2e16581cca10f190c297508583563d82841c2fd0a3618a2840c1b3012205ca053c0a71d1141fe13a8e40827304f409c5051806641424b6c1b705fd22ee45d82a512d941f61ef89da8c071324301507b827e17641615079979e0f145b8507789660bba83ac49d0b0541ce0ac8102827304e4011507186fe0e04310819b080541be0ca842ea0db17342174f0b827e3c2a835c5d10baa1212718c0ab0709180e15386028d97125c365460b80fe0d6a301c60b02f606143018e30a0d302ac7445067801e007c081502d801640b21dbc3f7079e10645928479076d41960268972a0c30f94535505b802a040a82cc0390d82040a365c3c3063a1b2c71ec447089214f41ce465d8cba38f282bc0c70f15414603b8022a09f01d401147398896112439c504b84122d12824c447089203541cf40df81be008a12fc54504bd1be631e830083b7126c0ed43f588b21be41fa504785f6164c31449f3835a27ca33cc0810cf141161c480a90e76410602b9040a087135c26884849c2b38540fa5041897e0cea81fc47108d2138a7ddc4991f7502b629b80ad06b135166ac8d4506c6305a2a7c5530a9e18a22cac5950c52154c20140ad815a091281ec6c5040e094e33f869b04a53b467688252a06f12d40f950318a92151c314502f81f203f47614cb38c7e394264fc58f0b1a1212442c6411ca91c8e200805506791c0624b87010a7e1c8a3a9c7531109143e2878cb30412080c64f50259632137a453c8a71101408e34f82470a3a4112680cfab00463b0c0258246991b07e41028d00990332046464fa388e6137a656c5070e2d0146239805097030184023804d0709143e6978fa31959029e0c6819501222e0428780fd014d00f601e8320a01b10dc2fd50058c36183c29750038aee0ba42fd4feb89a613642e44fdf89ba18fc29a4fdd89360f1406a8fc49f9f12cc27045298c6e06ac2944fc981aa034c6b244af895e2f9a640cc79067e3202134c0811f9609a40114dd9847e34f26abcdd9123135066ab8d41067e34e21f6c02707d933c624d8cf09d1f05a47474fbd8c7a40122cbc59720053e1e1528f869e1b142c7864f21892a2d3277ac5cd1de938ee2ce8f209c6f))) (q (ReplayFast.packedGroup 6 0x2c41c3474b8326062c0b8417382e61b0e2038313062e103c2c884030d8636ba38fc313062a14441c346c380320044048805e82e705cc18986bb16761e8c1888315062e0c6c6dd845d080e100c0c983491ebe1ea235dc0190022017a09ac1351ebd05ce3d2817308af0c4418a821682e7201c79c8173032a04d44148313062a115c1c08f97103d115e4168173032a02443b4882b02661fc409a882906260c541c886530d7505ce4158173105e221440341738f0e06bc22b88070e0e1bec36187f11ebe20a40b98313062a06d40488f370ed220b420b8653103e1f2c374c0b10e3d1b0e3c381af100e221441784570e161ab43618e191d8d1b0e12c82631f0e1f7a0b9c173036a201a35dc71f0f950516233847309a2051216fc1b505be05c2358c4ff0a4d1a4e0d7902b0d623e1a2b3c2dd145d1086738828286872e5c67042b9857233ac1058cc28573081c1028da2848f159c15c8247084241041a1804d00ca4114264900102923ad43498b931dae264c604469997fa33241b28cbc8d2708147bc45678572091c5f685670a66411403245678572091c21083f517da0d0c29082fd046627b4026806500c640040599045006a00dc12a86970d321bac33e80252082183c2648eb5093a072434983c10acd1a4e1f883f70b16314466b8ac3199d162e4c98c0288430ae41238ebf00c90fd634f8f5d0d650d0e032863f208a3942123c24705722f3476e8f5d1db612cc1778e4104ca2dac11882dd12d617ac7ed821109820ca456d834307ea10741d1c3a313450fd676e8211133a23bc4df89851e3e3cb435d43a391ce19bc4c0434395b626ec4e188f10c62116c38386b71e3e261a123c2b900ca02a4811804d048e1d1c08c90411dba018c01b90011c8208743498e030461091e7ae8ae5048d0b5e314842105ad0ae615c80648497092c43842d78a9e0ef215cc04d200237b41a182b907ea0b5c194858b099212dc451891d0c6a06bc1d185748b170134800806304620ca419d8471169e0b642c5434386860fd448c44c9871214c21a1c74b009a400415c8329036e39f42648931125e248431686e90156033c1c4892d0986141c27f83430d861492374c921125e0ca449486e91f1624b2374c4c306f1132671b82b90e960134031803720020b5c1948b5704961ba47c589e5139a276426483788dd31ba40db80ab019e0dcc1b08b168e9724141fac2d71c6e29b21bccccb1e190d0618d8dc285af0ae4026903f0e950ae602683f501920de41a084b31f9e06f41778469093e3d14116821700c63dc45a782bb05b20b5c15c8f07087d2e860ea806f10f30d941b08ba08d7306ac73a43419f2621e41bc88a3096e3d54026806307ea38dc1948d57035e1ae448d84590e161b641a08ff48d7312ec06480c5019a27b4026833d08e23d145a7822d05f20ae415b86b8897712ec2c882ee857713dc15d8224955b0d946f848799c6e21e45fd8b1694db29b46548aac97f70fd40268373067611c47b8835890f338dc1fa8b1510f22d5a58ac04d1eed21e606483610dd31ba40fc8b148dd330341038bfa86f301341fa8379071218fc5e6852e8b172404489891f11462464051850b1fe10d0618d834087eb0fd431f8bed0a650fd602686e90156162c1fa8fcf08d21d2e031900110f22d3a2c5c1b7204d0fd6374906915b6355c71b8d0907ea101460343f5914638dc0268329067a245c25d810d0e9624242c583f51235301e71b8d090dd241a456d8d57080e38ec451890911a2042c80789148dd338dc1948bcd1f26355c78988a3035e246c480891308b21ba47864bed8a223552495c10b054a3e02493c9271f2e24aa5f2c2e702e92f7e3078558978f15e425142439eba269c1214b9d831a184c12242438a6e090a134cfcb05a209a2244cdd119e233542448cd2971338cc6e24b6f9eba14da5b5c1c5009a0c4c019904e96cf08d427681dd000208521d6c3ad087d2d5e5ab8ca30402334a5abc20703f2341258bcb17040e07e46834b1799be08046524b158402301a55fc2df1d0d1a4e18981c3097e1a4c3a34aad94da32841008cc694db081c64649c5811a40b2465c513034922e6118807504551cee46588b88d27165c242468f840a157e24d855e899702ac28883890dbd10560958414883b3cbc22c43a3898640ca185c41915cd07c67bd8419079e27145ad83fb08f207c214bc3d916cd073e18583651a420a5c67d81cf07461b1465b43a3839e080429184ab09120d941858d6306c6358433d867d0d1a19243258b15099634442d08537100a0dac6af80451d8a0cd214bc1cf09120d8c1b2830b1ac2358c6b38d210a4632dc69086c5040e102c6af84a90cfa192c26585a11aba16945da8d6a83e32ab40d141cf86160d941b18d611ac61a3c67d8d690d2612d4041820d039e004c04081f116d609120e7c3a3039d07ce27a841b06b5073e1b2830b1ad21a3c67d83631ac2358c1068d670d2612d404181f103e6074420d841d039e01bc58b80cd03460a5c5b586290a5a384c272440b86e641021d1c30b06ca1a3c0258cfa83a319e476e8356839f0d9418583631ac2359c6b18d6908161a3c67d84b518d2009c58b84110832106c7e48d65071a0dd41ca852d208e35742718b57196e0f1c29e83a3039e0742349c377018a0e32347c365061635a43498d5f008a1a3c5c48d1106c6) (q (ReplayFast.packedGroup 6 0x132c40184919ff60b921b6c1a9017a1e7c17084ff102610cc405880f0c62043c03087c90362116c38387090dc61c6c5a085e710060b1c38f8195031a3dcc40780610f9218c40d8834581361f2a170c80f0c6201843e48457010606d43b2809b1dc506a640781a9102618c405e879f021e01843e4831305c204d440582e50e0e1c24371871b168217a440182c716761c7c3b280971c3606c43e542e59ffa203a170c80f0c6202f43cf810f05c2116c73a8709058e1c6c2f2855b04620b8e0b4828285c3203c0d78780835302f43cf85eb101e06a40dac0bd01221e7a0d4c0610f92141c29087651c2e06c4293410f862a0c5c2e28786817b0c4c08781a9017a2cec40941a9901e06ac31880610f920c5418b880308b61c1c38486e30cda1c6c5a08f3b10163c2c3f6814f06c61e92087c80f035618c40a185dd003a0c440088315062e1d9404a821708b610fc3848f0b0cda20ac3f640bd901e06ac31881430bba01843e4831106260c5418b850709fe11645dc87090e3620043d287ed1e1610fc6ee833f1b9d018603080bd021e25fc3cf881b0352204c0da82e10fda171427f86b9101d0b860da810f00c202f44bf881b0352204c3b488030f3e0c5418b8f0b0dba202a0dac061017a043c4bf881b0f3e0b2444787ec835302f4030810f12fe1e7c4078eed0422206c3378ee10fd9043e030897f00c2043c3f680bd0f3e203c0d5876910060c4418a880108aa1c1c37d841710160b142188807036a204c1c581a9010637920dac0bd0f3e06ac030810f0fda1da440184550e0e1bec20b880b05d2398c2e6844d05fa18ec7658ea50c5213042ad85b10b0a3ac440b41a98636148431b838b165634d2087ce631e0102f6030897f01522cf43f68315021e3bd440587691006024422b84170dfe1b6421b88071df620041c5831b0c7602f2087c06112fe206c0878efb0ed20e2a087c06112fe02a459e87ed0ed2200c18a8317101e20047fe870b0e0e1b6437d8417101604d423184330c1e201c18d80bd868a1304765406180c2043c05e81a9157e1eac7be86410f5d06a655f8776817b043c03082e305ca02f431e82e103521cac3b48567036a0c0a05ec313062e131412d872b0ace02f43d687bb106a221472a810d109218ac1538f19108502f63b4865b017a1e8c41087b7110a0db441240bd8cb602f455f8796817b02740d6824f017a3c44248465b8c5618bc72a87b08923093c04e85051e8212443d08885108906d60d681b50f461e5c3d587ad013a18dc7ac845a898b2afc3cd4491813a141412784c50cb50b960878777157e0182114c2e50f5d06a6172879a821f01841718767021e08a4352876906260c5c0d488270ffa1fac423809d05e204a412d85671072212c31b849083531da40d487dd0e563a7a0d4c66b02520bc416e81a9089602743b687e50ebe1cac2b386510f72210c32b8a928edb06a47b4866f0e120844336822f0ed7020c0a7466b8d4a06a43b487ef0faa1fdc04e872b0ace1ecc3fc8f591ed108a608786a505c606a43b48315062e0bcc08582dd0ed608a43f787f7089602747b487070ca2049c09587f5085e183c74c422983521da41148f29104508a6094810b05e606a4225809d0ca2061c33586bd029e3c7c041821104511dae16e81a9104e1ff4423844b013a04a454687131daa28bc425410f85c61da4087809d0f09043e3b4876b0d4a0b8c0d4810f0f2a1dec3be85c5059204a416e856706021e3c3c88611111a3b52087c7690ed61a9408781290ef91dae2258784821f043c38987951ed21e3a087c2f3035219cc082810f08fe11b423d847506260c5c3c484030c223a623b3cfbd00c11d7e1898317021604343adc7e504b620ca171c76f157e1d6c17187710ebe3ef43ba475f8d4a1d8433782111dbe0b740c68f3685c70b8c320877285c718dc55f875b03561da43b3845b0e1e14142258313062e1a943b082f105c6171e30685890b0e1d7c12d876a85c70c5418b85c10b8a171c3ba876d0c7a0b8c80e842e8def1bdc422863710911bde319863510851a2627f8d4e87e737f46e1839186be37821b7c79b04b61e9a1b6c4c513e50b1618a83170d11018603085130721018640787650ed2200c23f846d06220c4c18a83170362207c162880b1e161fb41b783f3103618c42e2845b0e1219b438d86f706da018440b882b0f3e10cc40385830ac617941af8db69057021c0a7406187220064008882b09ba0182415c3910c7e1da41c685348def1d943b4880303620fcc40d863108b61c1c18b8315058a202c78587ed013a112c4da8fad0dee202419588008def180440b87650ed206c41f9881b0c62116c385866507220c4c18b825b0fb21e041c68af51fbe1ed2300c313062e16242c387d904b620221f9c76907220e3437b436f8eca06c43b48803013a20ac30083f306dd20ae3b28769100602740d88e230ed20c4418a808310550b163b48311062a0b14415c38d1bc90b163b281b10ed20e4400e8011012a0b141c68e50903f1da4401838d103d0b163b488030c56183c22d82c50e0e3b343f64829842219ba40fc765003a004418a8f97101604d43cf80951fad1fc607f83ee8fbf098c13e439190261d943b48803013a0c4418a880f072206c431b8de50f97020c71147a585923e9a3b4c51d0ed11e1e3f685c31e16202a3b4c313062a) (ReplayFast.packedGroup 6 0x116c385866506260c5c206825b12561faa051c0a3157e0062051c133109a1e542ad87b107be18d40d7844506260c5c03080190fa60bd409a874101760a943f5825b107204346d88707028e40a404b809b01461dd44138d9117fd051e17a884103523d7c5ff81270eea026c32841358c6a04d205dc63506260c5c2d48a9d0b1202ea09ac70f1d5504ce030826102660f7c1b78019062e0c5421386310ab6111409a82c71d32184432181470f261e343bb87790f22170c75582c905ea141c38387170b0e16242a6877a828f190c1638317062a109c3188445035e116c38387090e360b7c1648147085e20fc42485c309fe1792217c1af08b61c2c39e86430c2210bc54e85ab0b5216242a687e709861f6a2a6c313062e096c6cb87f28a1f0c4c18b87bf04b61f32217c611054a047421787c11b2e1efa217c61105ea1d4404b80a31b221fbc6cb87dc85bf1ebc3cc87a90f5a0b7c17a85c319590dbe3078e9900310b7e18983170b0e16241b7413586220c5418b850f0b8217142e184270fea20fc3d4878d059a2b04353413384c2156c1ef813501da18c41738ea702661e343ac85c30362116c384871b0bca153416f413381da0b9c16f8631035e116c384871b026a04cc2fa842e85bf0b7c00c45f5835e03b4753854d89fe062409a85f50a9a20f22fac1270c62116c38386fb1dce0624188835f1b860e542a6cf37003109861ef826101fe15322f4c83104b61f8a2aac95f0e11153618883150a1731ec643835f192d09862ad83c1062e0f9c28582c704ea324c63580d70a1e170c2a682608a1f42147b081af0eed142e318855b06220c542858c7b190e143c3bb87a9035e170c22d87090e360d7c2f2450f8626320c18a8c87062231ec318855b0356116c38587090e7a1c6c1af85e50c0a170c41f85a90b4e0cfc28782a70f19143e1888c7b0abe3152285c315062e3d7c21381890c1e0c0c00c44e78c5e19c2248c313062a118e1c5839508ab02ac1c3442f8bca17142e187f4879b0bd403087ce879708c411682cf04490e66282850706e3208c3b487ce86db021c5584345869232d2175c1990c510b9624d8ed885c3125c29f825f0d521cdc52e429b8b260a6a16dc449088e0e92145c303137108e60dd849509d63e3c722423783623c9a0dacd1d003106ce131829b0532186453f41a9862a0c5c307863d084e21020b9c4ad046d02f630c85f681771fac12d8838804329b42874019901e00643cf81ab017a02ec40d80610f920c4c18a84550e0e1b8c0b9880b1682008440141738176206c030801d08f60c5418b8f0b044a0ba41154019862602f400c8803062a02ec40d80218156398c1c34019862a02ec40d8ef5101602f40d9801900c21f241b581a90fda173c16d813302e60e2c21b80211682024475288070dce1bd40da41a980c21f2418a80bb10363bd4372880a82e70b6c09990808043200405d80211035006640080bd0176206c1888313062a417440180190f3e3bd440583491f2e36e4010c4370636201a00cc80f10020c4c05e831520ba200c03087c90146142c22280bb10360bd423f802100320c4423a83170356115438386e306e22d04195880b10123c2c162843105ca096c1388807024e07d43ec831b0ca2340c1458d62817b05cc04180bd10261d9403087c91562203a0b9c80f017a204c3b280610f92115c55887650176206c18b81a910162cd40b941a98eca06a420880610f9202f440987651daa1c1c34a8239042202ec40d843b0ca6139c3f641a98176206c21b8173810e1e7a05ec0bb10361d9405e8173101e06c40d488030e3e06540c6819b10021154384866d05ca202c1708807086e1e7c043812b184e2a8a172c315062e41b2170c0bb1036203c0d884550e161bd418d81b507820c4c18b880b08760b940b782e101da18641e5840307322022172c43b01760bac40d42e181763a9440d41b587820c5418b855b0bda17d41e6842f01da1b420d4c765101e06c405e80610f9206a432a880a835302ec40d81b100c2007423d8315062e3c2c59a82250fda1e7c043822f058e3c520b9c457017b02ec40d8765003a004404a82ed017a201c21b810f8afe17ea05ec0bb10360bb40a180bd078205cc40040bd817a205c30083150176206c77a880b05da18ec03087c902d2203c31a81b108b61c1c3718b411006144429784c11d5e156c14140bd8176206c03087c906220c5c801857702d21d0c2aa87b50492265a05dc0610f920c5418b80bd0f3e203c31881a9021e178c17082e508c610cc30d88070ac613fc229881710261c342aa82e71c421ed46d58345036a1d9404d81b1049202ea1a2c0bd0bd61e7a172c1a906260b941a28803167617a21a2c80b00c212443e442e59016203c31880610f921d940d8845b0e0e1b8c1728b4110050b961b682e506890db62f481a8868b0b8405e879f0bba1c7c0ca818d08720b9c7b942e5901e18c43b281b100c20d143e4410f901e18c405e879f021e0db41728457036a1d940d8845b0e121c6c2f382c70d850b961b6880f0c62043c2ee8061003a11ec18a831705ca1d940d8845b0e121c6c2f382c708723c2c7f045e989fe204a172c1b506da203c318810f0bba018400e847b062a0c5c21c8f0b05ca0894384822f0e360b1c2f3436d835202f43cf80610f920c541708433101613fc409836d0eca))))) (q (q (q (ReplayFast.packedGroup 6 0x442fe442f802239da20bc0111cd5104e00885c887df004470f41178022045a1e6c0111b65008e0088022875f00442424399847e08b21b8c53f1f750dbe0e381c305350bae0cb82ea86db06ac7c441db8062076a1a5c49d095d0c461d483108693123c825434585aa3ba218bc01104660a3c761431589020eba0e0c1a7201d04260e0810886273664718431188e6404a183c1a72055013e25c804e860702ac36f42df9b62048e15281230e150b4e0c58302851f0a3c162c2c5038607142d78fab0482184c0c68e650ec50b16059800e851f1f1416e8eba8517071c0e282d51d6d01ce00880ab05f604642ce829d0f16418c03980ce84c3186430882cd203a0b0a007c00f002e017a117cb6f1791029e00880a68247162408586650d5a1cf40918f870b5203b47c642298a3a269a0dac4b5041a3a720d4c3f70d3d060e2d985b90c5105f603b8f02829b00442e985d7208501062568040828f06ac4a34135823216747564131982634cc1b28d46825b14f47dc8ed8824b125c18e410d8c7e137476541078c72252a082ccb1073634d200cc4ad01aa0102008c0190c820042051c593053d0276731853280c32e3461c8dbf06c630ba00ecc29003a30ea008c011081d00761e18c4280230074422801d013a1dcc051882500c21f443c981ad0022043432a883e8147028c37b801900221c7c0c68afa814700743c9809d0ee606b422d8019003a02743b980110e1a388405180870451028e00e809d0ee601843e8809b0f2606b405b409d802239f400c401d80223b1400e8313062e103412d809d01460414083838d024a2bec00c4107821a3df43f18db10e0e1bec371831509961f745a084170a1e3b843ea41058022043400e809d0d761e3431a831509961e1422987070dc61bec5a084170ef23b843be40a380220274189840d062a0c5c838863b04b6007431a8ec5021a028c26081051b621c2c383873d0dc63db43f187dd1682394428741058c6a041c3c640a38a6202761898317081a096c00e8011062a2bbc08290710c6a114c31a8445021a0c5418b870b0e0e199409680a30f1a1dec04e87910f0a0bcc26185051bee378c20987168147043418a892b0fc61f9c05187dc825b1e0c7be87da824b120c2368313062a062c0c685ff070d04160088e630921028e6d887070dc63e5c1a48ef307be378c0c08fa91bcd0076762801106260c5c051883304b61f943c782a5003a049437b8843020a1eac09686670e8216b4261881c825b1e3c0d38313062e096c7a187e4824b3c1400c401d8f1e0c4c18b825b0fca0a94085810d10761dbc0d6801d0cc62d4200ec76f003a111c1e686ab0ca20494147812d04b240243fb41258f560f343b7812b003a1942086c4310589041621b8311062e15fc3f840bb8ab60fba04ec47f08da11ec23a8313062e161c2c4878904b61dea04bc2d104c609ea008c011012e027442181b50f55027604b809c81470c4c18b85870b121d6a04ec845103a0e64423878f06260c5c27f8727081a096c3f24011812e0044423401d813a026c1b84011812e0064422862d0f1e069c0a18317062a028c21f8f0b0fee0074030847b044a0b741178143003a004404180950ce204c427f88428147007400882dd08ae25b404a409786220c5418b80a30176025c0a18105026a3c2c21f83ef01da043441f8125003104d605d80970146006431881ab08b61c243368061026603b409087c105ba25b4517876106da1fe2099c2dd0505049631881ab08b61c24336870b0cca0c4c18b81210fea049409189fb021617a2092c2cd054a1f7c3f1412185923af2086c6310356116c384866d029a018400c82c7021a1f444b687731d02159c424410d8c6206ac22d87090cda0534163801900c2170c3858665024a0434090810b054a048a090c1ab08b61efc7408a2f0fcd043631881ab08b61c243368061029a170c00c82c7024a1c2c3328313062e0a1412d8567026604340904133906a3a042874125824a25b45178770824b18c422d870f088a0c4c18b896d0eba0bd428385c6820b02ec04b80a30f2618c40d5845b0e1219b40a18311062a0c5c08287591056021c3be8f0b0f1a10fc095901b07dd04160d58313020a1e143b48b3b0ef21e0c3c885072031041631881ab08b61c2438d866d0e0e1bec37186b7062a0c5c1a2878d1e161df4164814f1e3e1e94460821106c61e4479d8eed0ef1025e05d863101460c4418b80970eee03fc1f784330f1a170c08281078f0a114c38386e30df62d0420b8779111e1df2082c7690ef20bd43c9844506260c5418b840d04b6114c3bd87070b121c5c28183870336100c3088e550f01025e05d8631014611141888313062a0c5c0d781050f5e03fc1f7843308b620fc38587070cca1b8c762883704b61fa457a87bd020e20943b480970e3e0e1c4248503034a1ac204bc313062e096c3f4810b05e6025c0c6819b015619442018773025a18445a887fb05a60a2a083cb4100c21f42082c1af017618c476780bb01460c4c18b8da7020a0a9426289b8820b06bc318844507820c1c1888313062e04d41f7845b0e161c1c39e86fb125604943cd8757020a05f40c1810d020e10cc3f087e30806170c7738e830b0a1c5c1a581330b5216b425383a10ac23e7209ac0ed01fe048c085879a826715042ae85a881771e540d7884d0c6a) (q (ReplayFast.packedGroup 6 0x189c253426b84d63f2a3c2c05b079a045c1aa8402813b032404e478380fa08923c0cf49087d1556318855508b51dfe0f08ebe8efb41042598e3b066d1dee21e8e3b20ed1de6133846c8eef033406280188b33166402047678c7e05121b6c2c906d918a657c81f9151101fe03f8356884718a421187668bb73fb42ed47658eca085a3bac0f901fa008a3b9c40d0b3a30923b8c41b0871068604f81a084730c3411c475f8ebe22da305c1390c151dbe48f82a112e91db60f787048d2b068c34a47698a2634f2253c50500460d542534767996233dc0fd8d2c8ecb04d4206476388ce11cc2c1435d80fe04e41ae47619bae371c19f8e008963045c1f784b08ebf0a9c4d0475d86b237921b7c36f0eb718fc0a28f9b0a5e16fc28685d88ce31284712459f800e19c400c44b18962167a135c26b1d45027631d809c8eb308347ad4751818e1d423abc6350c5a279a3a8c0c100d20f323a4c49709363184679474380ee0e1a2d5c32303a9010e0218e570b551d0605f81d506a903ee07d80228b8f046414985c7080d1cde158811700311cc631d852e8dbb004c36e47279576390434f447b88f63a5238fc117081917ce003833c8bdf17bc2f947178196030c00c46b180261ac237fc441087e0f3c78546fb8a2608cc14782fd0c7e153402046e58dca383a358c0090d6116665898599075d05fe0bf81468da325bc36889bc8baf175c1d746f79c0a169470045f38be60102216c13908591bd627a80408ddf3dbc6d646e7875603aa372c3c91b9d1b8e65e8cc7067e32fa36ec01b02351b6e034827e8db33904206455d8aba17e2368c2a511791b3e71d840c8d93185c313852e8d8f3edc61146c38a6e37922a0c6b90c32041a0b7cebb032a06342a0816e8d7710fc22085851fe511460e9809f00320fbc22846b98aee18e42fb46b1802a1582356c19502e306340b846ab8c32183c2df46a982c6056c00c46a788a61024140469582360062347c2fd047e12d426f854d032119c61ff83388cd700dc799466788ce07d2067c1b7019d19967928d4e8cc7198c46788e68cc722ec4e5465b8c860a7a32ace630321063e0c7819f019d194e40a877f054a1f5a213c585084d18f600783ef053e18f4321c6110c4214ca31ec63d0092017a31ec0a3053e12c426f4493880a100c30886190c42188c29984928973071c25c83cd01c20062314ccc11a5a07e467f442383fe0814653414d802a005c00984d1029904ee21182ea826f04ec09b80228c4b0e24717461d822203aa2eace3117010b361a885d520de0e1a130c263059a098230ac1951cda366c28a83848c0b14f42e44601824a1b2432584cf08c238e22ffc155003117a64bb82a5118916c603e80188a930d641ab84f50855151e11f904c85ab160c16a85470a9214ac296804085ab3e8c2c14007800e0b520c1c00703050b5e00382d68b2b001c7094551800e2b7a0f8c00703e1153e00390828887001c22144e9800e1652249c007204911fe003903488f7001c2a74453800e40c2228c0071c29113e0038ee4889b001c823442f800e2c62204c0070aa10fb6003847e86ab001c7bd4309800e11ea0d1c0071c9906860038e9a8333001c2294191800e10ba06cc0070b6101a600380d88083001c31440198346001e0038191033228cc5158a5a800f0fb42278191000e00645308409005e2f041e48a07079e2eb429e840d0b423eec54d401988a2064418486250342113451c83ed081217fc2f48041174a28dc53b8bf111fe00ac24b8af1048a241c1aa806b087a2f442748ad50a7a0062020c19114720fb420485ff0bd20d940c88493061218940d0844d08a228f44f886ef143a00bc47f89ff048a241c1ab84ed087a28a403489f90a7a01022f4c19106be28e40c88361146d06665238a3f0b420644003844f080e0f041f083cf033229845338a7b147214f44f8802b1c7106660c88319005e1804668853d166e066434785e88c03064418c8b4303321a3c55a45ff832211445e68a391506285a270c6490d8e2a5a21ec04b041a3bda0c8c1911416001a0c8ca8b000e1874226845116be28e41f6838b03220b9c30043ed94d2001a169c47308d613820ccc44f089a2c442ff853f0a7a0b4a0c8c00703220f741e783ed16f10646003861d0c2a06440cc844d08790fb65a48a5314262dcc1f68b648c033bf421f45ff95fa38e45884409800e0f7c20445fd896a13822fac4711df117a629e853f15421cc454342d385a62bda2f2c33f0abd10262dd840885a71b3c582426184c2365c14e860f05a517662bc8571075d029e17380a68b9303541e283a08b8f15ec13f42d580aa2b7209fc13f0bb20b4480b428986b613d42fc422185aa088414483ae8b67024c04681168b5f12641048ac70915053626b814d0b0a05022d6c5cd0bed010e4d2894d12de010c4d945ab91b22384474804311d909a631086130b7d05d617681748023004413441458022051205fc011017d16a60088a088b0f00448284585802241aa09cc011027115860088d008abb00447f5454d8022327a2a0c011205d143e0088f0e8a0b004436d425d80220972158c011056104be008812e898b004482944b98022418a257c0111579129e0088af2892300445b0448580222d4a241c0111f0911fe0088e5888f700447a5447580223c22236c0111d65115e008874888a7) (ReplayFast.packedGroup 6 0x90c2b08e93027616540da84250b8e1e2a09dc065019a0c147aa8bc7090a3b0409d86bf080a11046a044859e36171c242450f876201944bf83ab1f3e08b4098873f0cf220147f6450d818a3dd2268c37315962db2265c22d09933a2c36144c784860ff21d5c3ab1a7630621d5c35f06c6304215cc20504160eac15c44a79cd2364c49142719cc209c209dcf551ee201947d8804b0e8e3a746ec87771d2611cc2c78141111216e42bd813b0ae51216051859705d617d45a742eb843a0baa241c2e90a810a4e14981eb04fd0fbe1f7893288fb3904185825a88db246c72789c083d708740f585d887470e8c4ce4457849e222a226cf711eaa158425b43fd8cf241ec7e543ef921624b47be88a4877f186c2ac84ae82ef19140bb42a1922a25a4150873a8757315c1e28cd2871311cc1df4379895e0e121b7c75f12210cf626384c312390bae0f583ae859b004c03242bb891e081c768429d87921c0212ec2c5090907fe1628456834307fc314414d8c661d5a0a4c5150599051620c83d708d20d6c00d846b077904660e981a08223405424140c39d760972008c4f90c16004204ec8810492251202bc9171226240419583788027015c009836f0185015e06180130b26015c04e808f0116032a04ec013028a030c31f81110316064c08c852b089a027417d903b1ee20c2411682310576171c75f41458186004c02b832c8233030c009859300ae02742688cb320410396295852d05d5032e14e901507dd030e00986d900af004c17d81c700ae164c08c81450122023c04580c301960fbc00c80e508ea0dbc31f852b029a01020a2c11900ae004c2c982fb06de18fc0e381450a56135c0208409075e13dc116411980ae18fc0e380130a6214cc26b877880af046404e8b3b002613241c48643067a38dc76e821b00ae071c1d58119013a2cec26483890292091c1d8cc151a6a0d946a743ab811e120a19ec4b3053e38ec08a833c82330eac009808b038e023c1f782fb0192046432d43ab813a004c17d83ab076214ac3be852d207e2c2413186cf052a01044b585da856f08b415b823087630eac04e801305f63d547b8826307620a4c82087770bd63fb40a043b1802602747cd826304ce3dc40e38ebf053e143c71d8b4f15da00dc2388469045a3a8c3b243ab8026407c3218531053e14245e6843d1dda14dc3b24119838e031c060804b023200621a0c2071b3d0c4620683ab04b50276009809d011e022c06487590c86088e80a850e8233039423a409da076005c02d80592076004c3bf822d04620b447e584cb081a103c71d859d023241fc188843d03d241042628c250946088a00bc4dd0eb5004e009809d12d6004e00b801307fa0d040488f8b15b60c8c10680c908da194c406847d038a0ec223ec4c116761894194862b0aea1ffa236c0170026083475f83fd0182031c0648341081e10340488f8b15b6023c045808309b2130408b83cd0756124c1948bed179a14cc265862b0c2e1cdc5548fcb04560b1c23686d10aea198a236c43f1b390ff600b801309b2134c1a0805900b640ec116840f081a0ff45b6850908da129c06680c50a6e14342018623003204bc09c847c8a1b064c81d85eb0d76085a253d01f092511b6206840f07560ea41e6822384460eba1fec40d081e08b4118903b041a3afc26c84d309962cec1c48ea31f9602041ff83fd07ee288459782b7079a15641f386e680273d6c2988f9b0d92005c3518341019a03140098eed0436411423640138a620314066801700b6016480286c9099217ac1078231045a004c0fa82d10a6e11c4729822500321b74783847d887e085a236c7850819107e6628d8d1b2a17946d24341802e0af626e86a30eb502b617486b8802f005c04e896b002f107c15e8ebf015a40dc00a84b51dda089c77080171612138c138849d04f90af600b8f8b0e7e0af4056801709823e2c1a043b188fa0a3c72f878286832464451891d1212162450042bd815a3a343c4841e8087039400c4017883e0244056863f09a2135c00b82fd0a263afc3b48533206e391c38b86fa802f18fc20f80ad09ae023c04580c7019203042998627002e3aec2dd84a70092068c11582bd0551005e05685bb002e107c05684d71d1a18fc312850d019214cc7c5808b011e0c8c06380c10c86189c2dd8789058e269c048808308da129c0d18ec1024e010c2028cf9076211041a089268087010c76047898192108a286c41f011618fc06485330a1a189c05680c1018e135c04785bb0f123aec11584a7044a068c15ec2bd04f91e2620f8227011618fc31280c90a66269c0568e8d06463e2c3c1842312011e0e68b8d43046a33fa3b4c21d1dd9107e11887691f16107c39f41ff813e07ec0ff8a80883f18fc31280ad09ae1344284903b036a3afc1168537042e379429585b5083e1e0c0b58ba08ed302b42848769045918a6314809e8f0701047b882ba8ed33de45758c1e815b3d6c3c18f8b0e7e13243c48faf0ed23a74776821d015a119c7da8c1e8f13132475f87888f1b3dc47aa8063081a068c67c8f6b02811e2611685371ee215f450a8c1e8f073d6c81d875a8edf1dbc4614017802e071c749827e883f1aec20f82ea8ccf0ac43c14013802611c42348ace802715f400580130cce38923c3c5fb0b5a10ea38bc14d0e2d16ae04185ab0d91107e20f843e894f))) (q (ReplayFast.packedGroup 6 0xcac1c5428b8b760a2a02ac3ff00a912ae0268f6485e70bcc4b242df8c6a0b7a1e5c9a105be259209ec61b087e1bfc3c0813d20990b663088bde84ab1abc712405580aa046a0efc52304a905de7e5867905b205da067c4ab03bd029606780a507950de623483788b7f336c66642e1813e2ce45908bc317c20a1c17045b1808609fa2cec7491ce516667ff8c35095d165e2dd84e48b2312f4201458f8cf208b213dc22704f5162e021827a8b07185c7a645759956329c11a8cb08ae71b0c116456f9f9a08b225bc4b706c636f2082cd4d020a34fa11dc1e11eb906d63a980af0ac6231a0cdc23b036a066a11dcd4d19620824696417f82fe08ea2b4c43f02721aea100c9c50849036e1008b6680ff036c03f456588ee1d9a2b0c00f002620420a6c01f0e81019e0a6806688a3070c34742d583861142145c49d05a90a2603b828884430a2c110455d86022e7417f43af835e0eba2a9c24d10f912f630884bc8a9f2f5c04384228a4b18cc2924539833e189c36f40278a72009c0168c028a73314c0148bf4847f2c8c4e1415f83c608fa0abc15f02ae068a154c2a9070d0c5e10d83168a4f1cbc0ea4519848e35547ae81a48a2b1ddc1ff840c8a1f014455d40af9b1e2242028cedd00a2410423380ae82e332241b08bf882773f2c09d4159870a18540b840fd81fa045c0ac450d96de3f2a27bc6070a4d0c5e18b8240847f08fc24841ff922207fc44044f382b200220ccc1d3013e06620ffc24f133d014676e904103fe014412044f183a6027a270c55f19611326283860c82b305840ac8018858301bc5de83c317510afe2a18ae705820afc2a98f568013002482d40b9810e02e2263c02b180512f630c86210c46166225bc36115590ce6490890f124a19bc4694337882617da061c63b018614ca03cc0790b61084e19b833908e2084a253cc3b078a2fd2242c013001e1572236c2a512d10b5e1fc82d688bf18fc009844d9fca14ba217c2d1131101c6038874285bf06bc16f44278102131a212c1691e05108e470889f054a23ca20fc3e108810ebe0d881ab109d0e8e1f083df0505027604e891086df09f45188282833303e40cc434181fe0a0a199c69f03650a860e282a10bb10cae009838c85f712cc2f942d3885e0eba0a0c42702810a8627984f701b1041e034900681f715bc22f85688147040407d40a18942028203fc3e120e5017609c807e80af015c800804d00ca0324019805d0c4e175404f82fb0c460bf417b80490026028c25b81a116fa2cc4489832b1212245c143840314822c6a051c05700ca0324580805d80ca25fc02e805700ca031c80081a302aa00cc07681270192004c52580830846246448d86370e8a234202ec05700ba041c80080490066292c7aa80a31da63e842358888820f017402b8065200201240198a4b1eaa041c2dd80a300260b4c44441078666019402b805d0b42031c80081a300920134064803314963d541a08ad91f26028c6c98c81005a041c20383c10af62b4c44485391f75041e20285910542041c18d85651b850d0603280572002012402680c9002600cc5258f93014629b476084a68667017403280572002012402680c9002600cc5258f5506660b4c2dd80a311110cce6248f930042244202ec05d00ca015c063803306810176199805d00ae00cc5258065002613948008049009a03243b9873f1cd20e8a02ec33300ca015c048801309ca400402680c7019200cc525840d1c761cfc6c984b7089a0174310878c8667019402b90010092013406483330ee61cfc696433380ae40040268065002613940648c4906de00cc525840d081e0fc41e08d271a5e33d46948c5f09c20cca02ec0570066086402e41679d76059c83342a181460a821f7c2fb00863d8a11cc02d04710ee63088300875703d402140e18046010e070804287473c4c1f743818afe0a0a1bfcb2508f22d6a1a0c2f712da2ffc55f82cf0c221e3219ec26706b50c1669c8d5906ca305a098c3ab02610ae62c58ccc85270b3c7e5426789e21bd2117c0ab019d07ae20c83b8836b082c1028ce483370d04660413b87020dfc745818d03360aa2031cf5d0af9015e02b803700c601247da84691ee23efc58a85090afa1ac431086130b7e309202bc13b048e3dc403282cd084a01941668057045e3d741c58de480af015c09d8f5500ca292c1cc80351e0217ac4b58231058e07ac74e81b508e6163c444857b0ab6091c0328eef0992084417e8f931eaa0b341c58adb0dd216e40c182d70b82099c15082b912323d843b7426795b6091c28c83a30dc6081c48c8f61123d07ae2f5806502760e647808eef048e1324525803505fa015c7aa8f711e360b340f5829304ce1ddc0a082fd07160c1437440578276091c7b88065059a25fc116823105a2107c2be84b7209a3f2c2388de5183e0d0c77c80c50e7e11b410283871c760cf402b441f845a0b3409d82470992107c7ae838a883f04ec123822d04620b44108896b0bd601944bf82cd09ca3d547b88f1b149600d4242873f1d3a146460f846708e612f444485830c8a0e8c1e0854f0dc607cc103841e890b08b411884e504ce41fc2064267894609fc13382ea884b15f411684f909e614346f24305884a165209dcf7107620eac09884d11f3e143c03280cd1eaa08b42f5896b04622fac29b867909f23f34168857d0d62) (q (ReplayFast.packedGroup 6 0x6867218c98833f067c3138386832325cc388804700921aa208ac1150531032e1dc80ca81eb0f8482c409f91e238744324005800a05a40ec82e9083d001658381d9010638ac1288227013e38ac03781db0cf61a3401881a1010603d40c88be116422ba411a8bdb09da2ce410a8287000a0a320ecc1911c56020c07a827c8323015c7ea819083af0f9c20741b78072040c537801f020d06467fb809e831f3f4c1124177803e05dc3bb4107818e0304083817789e203aa0bac973009603aa0b1c3f51d1503860e38fcd010203820acc53d14f902f605e8540829b15dc31c8786827b12745f340019af234940ac8cfd197607e46c28495000219ec0ed8b451ad638ac6364001827a35cc0a68cbb1b0a12540ac8cfd03f21a3434386eb0d2235bc10f880506e635ac68a803109da2ca410a8c1d0002001473782cb0822084c23083f1074a0fdc6be413d829a32ec6c2815919fa07e409e8c1d06be35ac191803b1b06058c33d867f0d0e1a6c0ee81df007e3f9a0b1cd8506be35ac6c08cbb092a056467e81f9168a27dc636414d9b0a05340e78c1c829b056467e82351a2a05346b98227084d05366c2835f029a35aa0adc0350a0105666c2804b1af2073c56b8c1c829b33646c0413d86c63612096c20d00ad049e34f8e410a1d046e00f806481b3106433c408d893a16ec1ef808d20e9030e06c843701850366176810f01870064241840e803300641768819017a403420740bd9d7618e426a84db066d024e0ac8e5e803300642cb80928163184405e40938cee0bb417185fa811b17c42f6845305a500660098019071a0bb4061401985da08c4049811b086e3a4428882ed0106075400c8ea501b2103a00cc093023610dc748808303aa058c0ad808d0a220bb475d85cf0b9607cc0588019070e16cc17d40b181623f8208dc5110c76220c1768ebb0bf617e40ba849d08260a2425986ad070d024e31d801305da046c2c184850462024c0ae8155089d046e0b48676820b00cc064844e81d7083c02b40ab83ee015a052c51d070619e412240a38336041202ac05900ad007e02b805b0146136c71280551162007a02ac01f019201540378fcd00d321e40eb8a1880ab071402b820d0026007c1c580a309b6135402c805b014a0154310865500260e2c7ae80c9042e17ac09e405580ae016c02c820d0146135426d801f00260e2c05281c51eba033406280c900d241dc25d877b0322085c2b48417025e006c02a878a814b17045f58069838a1154150808109f23a8c2868679004615342e9826f0769007e00f8573014616ec052805701460834034808b01d501a602b805b0a020304063805700b6020c0938107078216840fb811b080a030406381070782015c02c80690156071c23a411b995e35446588d35025a3522055c0c7018201a402b805907da16840fb829b023611fc3a8828f0aea02ac68641278b4201bc12880f5177a2c6c018850105820dc2075c0c70182020c0ea84b904fd02ae24c81cb0d021c642b58fb30a7a35d2052c0c11d11007e05185bb02ee020c051805700b2007c05286270a720754718858702ce101483b40a580ae016c0518f9302ee007c10684d501d60a6c0638c2100b2008c240808301563a2444480a501da1a54093880d0ac240e43ce40eb818e020c0e380f518420f3200fc177018e020c05583ab00ae02ac02c8177018e006c041814d0146016c26d801f031e38c483b811709760c0c0db812f01f203aa0dbc0a30b7a015c02c80ab018e006c00f8083029a16840db861f00de07542ac85a906a229cc17041b780ae0164063801f00b60064133860a831f188428283be82ef015c05184db00b2016c0bb801b003e16ec0c784af036e09b418a41b7803e12bc3108407076609b41df418f80ae028c0c78177003e006c18181b708f216542e8835a836f063c18185a909ea16520bbd03b00ae0f3411680811bc902962dd840502062222051c17700ae083400980a307163d7406680c5019226a45d9805900b63d1411681d9036e0dd404086791f9a008c55484b1014906de22a81a5036d076605180c902ee14240de8c1e836f34c460783631a5505de02b820d0026028c1c58f5d019214244d4856d098208b43338177036e0ca43bd81d905ee14520ecc5eb072106de7ae8455026306940984177810215f2052c29302ed028e2848057041a07dc05180a5179a076469640a58146142400989a90ada015c106805900b63d7405580a520ee34b40d283030c163de46ce808308ea044c2939056814b0e140d28d2c8147015c106805b0982028c7ae80ab20d2029482e83850c42140c30981a517fe06dc111829f00ee407a0dbc0130da23f442948422814b028c83480ab00ae08347ae8013135215b402c84c1065241dc3bd839105ee02940db8e6508ea184c0898303155239721c8c01315b63f1c368841d1fa1028e2848013135215b402b820d00b22f34051855b12fe0e4436180c1018e11d41138a550b150e46009805700b208b411580830182031c23a8091058e0fbc21186d11fa20b441748c2b1616262a051c05700b207dc2e3822d0182031c72f822d08ea022c048822b05d20e4422083ad0146187c2d845c78d86015c02c80c1018e11d41138a55008609f21c8cbd31b860b9433d86870722375c68d8d0b0cca1a422c5c0690b1517062598b748657) (ReplayFast.packedGroup 6 0x278c4668603030a05ec36b86d50d0a193c7908e3d153d06161ee8b8682f70a940bd8185040a3d9c148416b93c223f427f808713be004c44d416580f62a3c01580fd02ae2d640b28b6316d2020c06c822c82cb00a40b0c2551c79055e1b1802a81fb0f0403d802b02c2055c195831502ca2d8c1e38a5100560cac0d1837706ea101c128816b1d76073c04080fc839f05ac4594165888e11140d18419061603641bb84390876073c8048ae103e226540b282ab168d0c561b2802a840b112c2248b0e82af0584015836516d102fe007815b1722055c05f41a386c60d945ac416187823d1a015c02b16e23d4c5ee407f8cba38f2015c02b171e0d840ed8ba2805701ec59f802b179e0f0c71e86f30d0a2c341028aae805700ac5f4801f00f62f741e78315079229d40ad8f65006a01fc0b081a2862b111c222836113b610645d1402b805601ec2238445067e0d843658ba3179e2f7420c89c8801b2a54552800d153d0c361e88a2686130f445d54205893208145a64125867e0494183ce4b0e710bf61e48a6a85f70cfc39c407b97de2acc03d8a3b05f60d945bb42fb9ea62f8a03dcbe300f633645bb407b977e03241af8ba700ee2f8c212807b02e22f542db83c50cf61bac82442f9846e38020f7c5a503de2912125c6e904950bde4a48641081d06764658532829b27a417b8f931356252429d88eb033a147476e8f010422260c0a6866f136106764f482f70a7606740a6c2e9029906764f482f71f2614ec009832b033a11046fe42f792fe26ba124cc0b06ca342a002c00504910946002825080f7001403d4191800a06420abc00502ad01e60028078820b0014082408d800a0232145c005051503f600280fc85db00142794147800a051a175c0050679010e002804285c700143c242e1800a1a9a16bc0050b3d060e002818285a700142a841f1800a07c2165c00520ad0b1600284e88583001422942a9800a1e2a150c00515510a6e0028408853300141aa428f800a0c220d1c005034501060028040800f00140aa877502ba001a120c1ab1ed2399c0a740a992e617aa005c00b051d023e00280a90482078c77785170a360b142ec822d11ea023c23a85050db50a3e00d831684db0b742ae412382460c1a0cfc2d1033d092e7e582a883bf07dc0ef824f049507a61e78b5a81b71a3434380da83ab001413641b38af60d020cfcebb0b2606cc3ef8d9703d215e42b885d6833b26c427f89ac832f0bd426440bb91720ab4118406f9a9a12a469f4069935e11b439d400580de01a400280bb07290016002806f0cd601a431386170ade067c284852f071d01be0cb8069033a05da034c069000a0f745d740699e8e00160348083000901a603782f905fa26240344103806a0f845378102800b00140ea41198bda17c408c428987ee3f620f5c3f703d501ee1e7807a83d70f3c0f5801b076d09be1f885450b91099e49c8467064d051629e848a801b05141eb8e29001600341bf4255892a1a2a11bc23706be0d8c1338c2d1ea60952133c23706be099c6e2826f04a909c61fd840684df01bc136c0c90321099e66c825584ce12540dd823706c60d7c275830d1b9a311c01d8f171c560f041e883e31e7a32547038e0d005a1ca4112853d0cf60d3438a86eb0c8e0e8401f83f1065e09546ed426799da08dc1af8cd3046e0d8c1af8cd91c4e0c7a11bc237186e37ac7a984b6846f37ac11b8b9f0321094612484410876103c22e86390bde16b2124c3df054617c42f6845d008108de0648de2846b03fc3884225869e4222111c0050ea108562bb821482f3057400285fe8297007c31e4011838a00420a3c2d708f502ee00285aa815b07141754017844608c400b80130176268c0a388e7015a2604094814b133e267431b8223116e020c3a280f3133210c408740ad8176268c0a585cd002e004c4cf899d0c6e088c45b813f015a0f2a0a5c017002602ec4d1814711ce22dc4ce81af133e18dc111899b025608944cc80f31d561c2433681790295089600b80130176268c0a388e7133604ac4ce899f0c6e088c2bf823101061d140768282817708944c085dd002e22dc009899d035e267c31b82230a7608c4473808308b613fc384866d0dc20da41b38319068e08d44cd843f0256170c20a814b12c215541cb80ed0176266211ac543027e1c0c785844107b60f640d04225802e22dc4ce81af044614ec11888e701061bf2111c2e704460ba44d1422391ce005c009899f116e069c16382d1130223043a6870f08b2267210ac2e90179051e0488676813b3da43378709042219b43b5822c802f267400b821511cd005e00b89a1110218d44a2809b028d005e04e88a7001e005a10ac99d1102251404d85eb010608da109c0ff15c507e60d78e2c83e707cc672848d199907ce247849b1b89077e44a89570492248a0d0c27f0842168a03dc3e9083211e403d83bd16060d520b8cc91034231fc64e817106ca1c845fc41dd86e62db20edc373065505c60d0817118fd068601b81a082e3004c18c8171190a01340ed897317f1076e1b28c9c82e3316463f81711936148463381d98062123c10387051e6a1ad20b8cc9102e2142463f4171803e046c0fb820d18b2319c62d8c7703b619ec3438a6f172205c46428045095a1a440b986f104660a141438c5d000210841384171803e01340de897302e1)))) (q (q (ReplayFast.packedGroup 6 0x41944b98049081a38ec1628889046a103a044c5670a5614b407b820d09b2137426980130bd606e4206823105a217ac1168a6f1722003c71d80f904fe022408180bf051e05040de82c51d4503e615b82d281d303a444440f7859a03e457f83df09a607dc1f383d307823efc00985bb093a08c411588b9055a050c3a58a6f16d6045c296852b05c23a8c2858bd3005a0724341866101ee03547048dcb06be37a208bc493081903e600980f917220b9c15640fd99f225ca07cc2cd15fe0f7c7df85bb045a134c24e83051cb6085c465852d05823a8a046c5bb069615b45d9808c800b00140cb40e7800a19d2072c005030d038e002865081af001433940a19fc6083a044c0491ec900ae61f85231881006e29e8255074100366f78de91586321a002c01b0056003424e84b30b76137c0099065000900ae015801b001a16ec5da8b8680ff0f4c144401b8056001400d8b330e662cb200dc0050066035c03f802b001a02845bf8a99009a022452f83490cf61bac00d8bab07a60fdc14486b301c6039c165805e8113001402b800d07ce3d940b381b70112088a06bc02b000a2e2c3998bb680ff00ac002800d1f7e2d743998b5480f704947b2402b801a00ac03d83d301ae0014006803301922e4403f809481af00ac050c0050192028203dc02b00f600140ea8bc480ff0064145402b805601ec0028b5d175601fc2348bbb06be2e541f48bb080ff01ec5d5802b16ba01fc19f80e5176d01fe06b86490e3a01ec5d5802b16ba03945db84a90156133c2d0800d07a62adc5dd800d07a6152c002835f00fd039600683d3000a16ec00f8ab7001e2eec00c80e481af00ac5ae800d040a0bec06b407f972a01dc5d8841900fe13ea03dc00500f600ec338800c814305d4002407b80f62d7400281d516d101ee03d83c5078203f405086ed0da603e207ec0fd0cf6192417d8005022e00340a48277164d052657f800c80f7112c223844900f64124050839f073a000c23083350dae1a1407ec00501fa045e52f81d514d503f6006805704ee07dc1728a8480f71bb4369807b01f30bec102800d01f216ec58f81d7148503e60028a71176e2b440648fe280f703e437686d3040a003403d80d7958a2c7c5db407b81f21bb436986f30d0a01ec5558057093607dc5a2407b800a07540068205163e2b3200dc3c52091001606b832b01fa006c06b800d02920dd4002401b822e2f940aa8157086610d408b80d700f60c6400d800d088a0d841b28ba314ea0dcc20c8b8f20f2271c19f828b17d1055e03d800d088e11144e4831b20f9055619580d68293006c03d836106ca2e8a08bc00d04f208c207ec07b00360d945ee40d7803601ec1b28bba80f700347df8b6916e201ec1958b5c80f7006c0d18b5d001a0dd41ef8bb5030617b43b8401b801a006c4f7807b064a2842050c54501ae0b6a03dc00d144628d4516835f1436006c4f783e7088a0cac03d872f04f20dd418d85b9133a3b1c002401b945a006c1ef800c8037006c516402b9f7e003200dc00d00360284508401b80560f14513800d0a9628d41af8a1b052e106427d801b087201fe1fc85f105d500ae0158a1100fe28d207cc33f060e2a5a03fc35f143601ee511800d088e111419589db08362ed41ba818280570284006c0f91e8e003401580f9061a003401580fd13de01ec2238156805703e40a480f919b203f4535802b01f23364552402b8056032407c8f1707a2336403d8bc5005a293403f40fd9c5603e607e8b6902c203f403d811701f20f0c17e8bc51eca056c092c049008e05e207cc11702c2003c07e8bdd024a29ac1af8b9b00ee05f40aa815d01f20a3a092c0fd17ba00ac03d802f06be2e6c03b84d1170e04945ec812d159a081436b86850e522a9208bc0fd022d058607e802b0192045e0068a2c81fb03f40ea802a81fb003450880fd13de003451a807b07920d7c50d8447022e289c0abc22513e9045e2238445079e10644ed40fd801a28d44fa8117144e03f41af8a1a81fb0f6c20c8a6301f9045e018800d146a01ec1e1816081fb003450683db088e111420c80d9061627f415f8a0505562652015c00d00f6288c5d880fd022e2eac0158b5d07923a3c52f414987823c5a08bc3c319b22d7207ecbb1001a288c03d80fd16ba045c5d58e3d0de61a1478b83eb14be1ca454c41179762003451180fd16ba00ec1eb832081fb2ec403d8bbb001a288c54c81171756052407e835f172a0fa423c86c103d105261af8b95083239bc0f58312822f00c40b040fd828605a40b68a5f1696178c14e8b1d079e0c2c1af8b9481cb0d7c5ca8077055e0304063805705320f32015c07b001a288c01d8e2b14be0c842238a99044a0c22006c00d17760d945ae8f5317610036015836502ca00341e88f46801b05940ab80fd00f600345cc8e3d0de61a145cd89f714b21ca454a400d82ca055c07e802b00f6111c10f800d02f63d1c195835301ca045c5e28aa5044a418208bc449088a10cc218816a81cb0cac0a48f4701ca38f4379868507ba0f94552872914d503962028b85040a2b240e181171796127c25a84bd0b0a137c1ee80e50855045e1028ac90386112c22484a9066a00fc01b81391c7e045c0bb417b888e112422289dd043e05ea006c6d70daa1a143278e3d001a2f1439489f714c905ee12d8447088a276c4e4897d080a) (q (ReplayFast.packedGroup 6 0x384402b8089019d03f618c817107820f14705855716b60182023c0471c1d03ee24a8e9681733c4405c40f583021962074c08700b9025e138817680730b44131809703da041401c813713d60442067c01f072902961e98146814715c42bc825c811f0a0c01a897080e30ba439a869d068a166c110405d89fe139a021c057003e1a8c021805d0116088a021c01f0d46031c02c80c1008611d202ec08b04f6015c00f86a300660164011820f024e017406380c108860c4202ec0c900ae013c00f820f024e01740198059016607dc0fa84671c4a12244bf81cb0cfe1a6c0fb802d05f2005c3b0852304ad017602b801f0d46083c06380c90182013c1c1904104f6091431082e3011e1032027c03300ee0abc00f80c100b2032406380710d46083c0118223009e19e429b80a30542044c0b1404f824e013c1148244809f013c238847905aa0de402e404f80460d643058e310c3a013a038c0c7038e01c2051c22707f902861ca802c811b3f6c168833280e713e46f2406f93aa2264126895a80db0224032402980da00c40148c2880db131c666403d8142015a017c0651c7e012c10740038d421a1c14382030c9a000c067402d805a14240168fbf1aa232c424c803d18c634b401b8d4d06921694340871902b23bc46a4402d807a318c69a802d005d00f601e83e51a6a0f0402b806f003e35340fb8cb1006201b201ec06f003e00bc01e8d3480df00d402f8d4b008f0f84023402f863200bc039806f00e60c640178d4b07c2041c07a407386320ec2037c1691a9500be0cd802e80db1304036802f805e318a036cd3509c2130462484ab098234d40368d5107ce09dc0a68cb101d608cc2af8727189101b62608d351a5a16943008c49196234b4260870501d61a040d48719028a3522016c02d00da015c69a8d51092e35241e2801f03ee32c47f781430e220ec2036c01f001e01b2016c01f001e00b4036c0f7011a352a016c0ab196234d469682b31a7e03b4172802d0cf611cc25a868719ee01cc0b98d23050a03a2016cd35196234b40368d5105ca19ec375806f1a7e028c6a48687003e03b4096805714de33dc01681730aae0a1444440a385ca0f2434087190cf61a1c00f849b1fde05647ee8143054a1c440968173049101be83b82b307e218146a4402f805e32c469a82e50d021c640518d510cf6192405283c11a960f146a483270a9634fc624806f1a860ec427d841900ee0fc41ab836b0661029669a82e50cf61bac24d855f18920c9c1778d4907e203541cf8a910822050c6a583df0875028e6a68d2d1a6a32c424d85a502b2028c1938d48805f35346968cb11a6a0b943408719093600bc25280a51aa216940f783c90d1203ea052c0a501a712fc07540a59a9a32c469a82e50d061b3407680a31a7e168454b83c11a960f143b18d4918ca0c2c6a1402d9962348c69a81f7005a0b9467b8683041a1b346a680a5097e028c69f85a10b4a2a5c6a883c11a9604643b140a59a9a32c469a82e50cf61bac02580d3014616940528d5081a70c9c34f826f1a9102966a68cb11a6a0b9434186cd1a7e2a5c1e08d4b078a35242a58d43076213ec20c807708fa07440fa402d9a460a1c0e980d303ee083c658802d051a35447df8073850e34d4172867b0d0e1a840b9825f1a7e0acc6a44071879a0304021403b88e211a40a5401b801a00ec19186711c563d1c7a98ed307a211a4237801b00e201cc06482f91bea37546f08dfd19c637fc645853d095208e2039c01b00762ae2038c2af1cba015c064807300b204e200dc01b064614c403880131f363d1c1e880fd0819006e0488ed3090e3d1c1e883c11ea638ac03281f70286006a039c42b0852186c03b8e310a91006e1ca8ce319163fbc6fa400d9ea6099c0068fbf19de383c7048f470a7a0f041f28c9701aa02941f8834f074100367df8fb51e8e38ac7a9804d04ce0294335846708d211bc1e0833b07e20ffc202807302ae054410f801b06c605540068c87005a09520a8ce2b1ea63d1c335804d1f6a11bc7df8267014a11a4233833b07fe10140ab807307e20f040138ce31bfe30f41b1853d04aa05420abc057009a00dc39982cb0c160e0c18181a51a9501ce7a382671ea6055c399807282af31146fa8363043e37a20aacce3043e33720a8c00d0742087c06a8c8a803730145fb8c4b01aa00b400d40a59f6a119c17740739da6119c71a846f08d200ec1ee83d1009a015c1778b6d080a19ac06082cb018e01cc09c860b014a0c0c55d85191aa5052e271808909bd04ee745813a829300cc11840e58252039435e82b48283081c247876c827b2fd463c8365191d049663981251ea631ba092cc7506ca2fcc63881d518e5002e005824280db04f4044806c822f37f42f18dfe822b022402b410583ce0452081c15112a1039e79180e6809302242984047808e012417640bf87320692038c2bd0026003c3ad832b0e6614ac03884d70aca18fc009800f0b6a02fc1c38195031a041205fc0410b0a0baa03dc07b0e210226044864301ee083426c84dd00262e4453780bf0066052c207840d01fa0f541d48888817f13740448013045a190c26c840f081a02fc08181171bca08b407b820d09b2134c75182d9056e143208bc3cf074e19e410b4103927233e471f40bf89ba067428483b08113004c537852b0a5a03dc10684dd0112) (ReplayFast.packedGroup 6 0x3e0c4bd40419dba08447ae81d3047601044e7898d11ee23147c8897680833b74108823b007f00cc33788fb11c63df44504033916a26447be8962804f2734449824d12a9008e43388f9049a236a00fc98f10fe093449e400d8022007c00380231e8e0f4400880071f6a12842438f4707821424019800d1bfa00440558041004e338c0e6867b037637d46fd8dff1baa0c3c53c853d095213f2019c0111ea6001a011c01100e6007e18c803f0066031c02b80c100aa02440458043003e070c0118299009d007e02b801f041d010e02b801f041e024402a80110386010c2df403f802200b400f8319007e00542b9822f012500fe00f80eb0d3e0fc4008904120d202ac02b807706f61a8c18c82b9045a396c040867901b20f3420880d1007e0f04128403f85ca19ec3758319073e00fc6fc4077802230ca039c01b000d01ae27b855480b715dc06182e9011e0ba402cc3a3021d011611b8c4c808338ac00340359e620102010c06b1e9e2ca2003c045000e00b40318246800f14c40168b89004237140038c29046600b481e8ccc800f00b46e28d8b041600845c48233199a001c63c82530691001e666802d1b8a362c1058a25004219ec3468077006a011402c800f000e0252010c073004210bc6f2402181060084016805905d20b4417380af00a2027c12088ae804301140108abb00b60b74115405b808a01e40a4823111722dac13280ca804300840168b891b8e07dc6e28d0300b6346403980798526089c6f24073808a013402c814900bd016e5c180db0d2d0086022802d1c6e00845c48106808b015c024807d005a0114005807a808b07dc03e8db5005a2afc32082dd0602333417f8611031601cc21e805b1a060a7c0e584ad008a19ec34386f11a321034201815b00760682039cccd1b6a00b46e2801503e601cc51240778466086c03b807880fb015c0fb84cb199a08cc6da805902ea016c106872d1a0501e668c81bf1b7101ce33e864b1712133202cc059018e00a40168ccd00ae07dc00f8dc50e0a19fc34d80b3045a371c6f28019010219a202cc057199a016400f897f005a2cbc80f8e7f0552005c00a904101d50166048801f00b21a8c021405b892a371a008c8b1038a01cc02b805900b60314066807901c2020433c84f90c16008c15082990226103403e8e43083603ec33c805700b2031402d808109f20714305807d083601cc00f84a304ba004203ec0c5038a015c02d8059004603341508113053210ac307808c80f30cac06e81c500ae016402d80c9018a033403c8193025e0ac409c824b087e003410b4079802601f4231832b038a015c00f859900ae0cac009807d08c61ba403c80c9034a351203cc01300fa118c30d832b0dd201e406e805700b603247218465012e101409840978656071402b801f0b32103203ec177003e034c71a4079838a01cc02b805900b60314066801f00260a641e6807d00f2025c1fd840d04d21aac231842d01610376064896a81631c8c2008388812f0f3c04b408d80e6007c30c8a0280e70234039840e811b15dc7df857b00ae032406280a30a7608c4168822d1f96110410b407387be007c02b86a30af63efc06482170656015c02c805b00e60d4c09c871f02ed01ce064858e80a706ac04e40519276154c4c3403b81ee002a00cc0730459002608a8009003200ec0f088e500a20874228846b01b900ee00c800905d22aec05e8231045600ec0468b7a8033002400c805305d202f4118822b007601c45bd40538032002425a81f500a60ba405e80b11d5a17ea00cc11500120784472801917660376174836e80330854004c1150bfa139400c900318020ba41d1828304fa03740048ef7006a1242072c1b11b5a03d437740cf8252039475480e681273a2c00b407b802a005a03ac2190e9e3b74195853480c70224005c0630066007c005849d00ea01ec07e400b825a002c0318033003e01d611582e71571002e03180cf003e142403a8227055a002c01d807b02964044259819101260fca005c057003e018c03a82ad019e089c28484d502220fcc00584f91b3609aa088c01f0321018e0678509023608346f2822d0d86020427c8062820f019448d82dd12da246a082c62d034e048a07dc58d0ab1029e51285b71f4a31f200ac01502ea08b411882d102761b0a023cbd7084605fc368401580ae01643518015014e2b641078043203e08c426580fb065a09d4134804681f726dc023ce310ae5005602b86a300b2029c56c80150087030406384750532010a01fcdc106ca30ea00ac40d081e407c02b86a31cb62ed41e7822d094601cc2c8400199e60054055803f141e00fc6e9800100ca313c6ad80471bbe0e54290808903b23842023c1db06c237ca000c03f189e374c000801f1c22011c02b80c5019a016c6ad86c50d0619f4366864b01f60cfc6ef806103ba0dcc238847706ba0b5a07dcdd30062167418e83c100c2076c2078a571bbd011e507803f80022b5c7024001807e01340258ddf1a1e12b40238171000203ec6d481fb0a1216745a2867b0d0e356c3788d1f01fb089c14140fb8002011c0b8804b1a1e01346ef8e1101f607f45a286830d9a38140ea801b1ba61b9454b4001815600046e980159ea6383a000c04702e2012c687804d1bbe005418c849b1c1e36a45a2867b0d061a1c3668173050e000407e8a97141e))) (q (ReplayFast.packedGroup 6 0x142ee84ff087e018a002c03d012e0264022802700ba025401580730136014c7b4870f0c5e0104283813f006619040188589000a027c2ef8f7f0085027e04c8045004e0254015805d00e6026c02982cf1bda020c04f828301da054a04fc095005601742ad8b0a81373da4384871b0cda1c1c35b85c5059213bc0908e8504b203b42ad82dd0501025e04b804501330ba437c8026812f00f404a80730056037c04e8052812b2afc0134021804203bc75c40219daa1c2433681b1004203c40904063802237f2012c02505ba22e2012c0251d3100066d080011bf21bdc0ac40258c22018a009c0130049014600980508127004c0834039802600e203ec01300f901ee009807a80ef004c03b406d802601b2032c01300c9018600980608123004c322405d80260172047c013129d00a600980288117004c4a0408580262372016c8d1002623c4127802c8023004c008400d80260032010ced50e121c6c33687070d6e1c4c31882f10f4a13bc094814f0b8a19bc04285e70a7e042404580e301320082046c0570aee02f2037c06f1231005e26180088017005c005408b85ea026c06b4089847a0972006c00d014100be006802e810300341004051801a014201cc00d0369003e007803880ff003405d407d801a027a03dc00d047d01e60068a6e80ef00340574075801a153a039c00d075d01be006845680db00343aa4067801a2572032c00d115d018e00784c480c30034463405f801a2e4202ec00d10b90156006886c80a7003442a404f801a218a026c00d10d501260068876808f00344374045801a2182021c00d10b101060068850807f003443a403d801a216a019c00d10a500c6006885e805b0034432402b801a213a014c00d10e5009e0068856801f0034007402592ce253a00fc00d007900760068174802300441ca40138026019401380130112083c025805f004a05d411882c7005e12245c8844d0c5600742889087009207dc00f8521081a103c5da83c100520d0c60f804500c216bc230865e8053103c11681db09f219e409a8433008e1a647cf85e11da1009e009808902ea08b4017801d1f364014024801f042e10341b986791ed634da00fc11508bd00761958017802601b429840038006310c00b803b0a61000e2ad8017022a000a00bc01f002e0c6400e802d04623794006822d052622fa001cc23180630fc3638002803b015c119801d186207dc00b8c0309360c640148033005900760fb80270b42005c601849b063200a400f81cd07ea10141fb873b00620072013c02d0466005c601849b063200a40138c31005607dc019c1cd0cf61a1c3488c0b0012005c18c820d002900ae00b83190012139400a4027848e005c601849b063200a400f81f7039a19ec375800d07ea0fc41fb8c3b004e083c0258f651fba2fd2013cc3b002e0c6401d8c43003a08c43028fc117ea09cc60d401f80ae00ac00b8c0309360c64014801f18460a9c0e6867f0d3619ec3758a1f007630fc019802d009600340048a6f1eca130c00a807f17ea095c15d80270d3e30ec08e811f013602dc1f880d51fde195c1cf812b01c500ce015803b01d500ae00f80630d8d007e611801f007630fc6018209002e0c64014848d039a19f43258fc3186200cc5fa8c231806005c01d8c3f0412123418c8029039a19f43258fc3186219ec375802d01d606a434f8c3b07e21724230802b028100ce026800d1ec900c600b8c23007630fc60182090cfa192c7e18c31004f013400b80eb001a06a47b284a6803f007c011c0630235007e61f8c231806000e00b8c43092e0c640188a4504120e6c33d868118621c6400f81a907ee302c0018c1b07760f3c72d401f9886005c18c8c3b003a293a00bcc291e8e30a41ee8c3c80130034004802300c9002600f803f0012005c47382e7004d005e00f803f116e005c447898100122204019804113460ba40134041835a03a2004c01f0082010c4d185770012120a021c01f009e239c01f8965116e042c44081ad0086260417980330b8a0b2406780b500b9013e00f81ff002e01040f181e5001e0b9c027819905062a9c2ec404f85ce05bc28f80a304361dd45714043803e223c00b4041803e07fc005820e807f007c00b81ff00163e6200fc033003e00fc434824d12061a947de82dd1d0e15741088338807f00cc12781df0d4a21fc7de8abf11262264433882904d900ce4cf801f1246077c352898f112a3ef455f89cd13aa3cac47c4027933a25944d082df116d008e044801f002e144c398801f002e008c289808905a201d2011c023003e005c024832b1eba078c05440238112008c00f80171f32007c0ba822d0422267401f89a28047007c0868016803f159c013801f006619040114027803e1cac01340338d4a009a011c01f00820e4c4c689cf157e3ef416e85e911ee27441648d86803f190401988ad035e2afc7de8e9905ba008c03786110c1e0bfc04e8189003d00ce352803310b222d40d88abf1f7a010c4504033835e013c352872b157e3ef416e8f7d0066157447d882913ad013e352872b12c62afc7de88e3013a25ea021c09d1191010655f8fbd0c820b7474c82ff0c22183c0c48041115a01bc011802700a6007e00f8d9705860964021804f049a274c3498978809f21ec082889680872564349893680833d7411d8f5103a6010446489d700ce) (q (ReplayFast.packedGroup 5 0x5c14d801a8007015c320800b0006001a005c007001e0834009832b0015003e17382d100b6003c0064007805e0074003401b800a099400d400f8466003a002c0890009006e119818e8003000415c401980021b8a00acf990009004e7ae80048023000467440078002004415c4003807600ca000c01f0002006c0558001006e19c414182e905ba0b445718023001a08b40108013041e01e40af40018156008c05386810e320044003848900ae017c006801d001200646f28e5b1bda17ac00180150afa1d74592813d1ef20d941be8f990002028c03a402195b6024c037802d121a027403d4017845a151c251827f01f20a6c05682950069003e56d800f00c9004e141806515c60b441749055001f01f4028809d00ed00160098025000a0b44007401380420092002c025002e001452482310106009400b85dd000a009c01c82f71156004c0fc87090dc23fa44a24027804a005c2ee800f000a015c0cf89350c622364455810b03820bdc2bd828301da1bba00bc025002e00844a94025802e2532010c2e90061003e00b800f00ee0032007c00f004a008401380288043005c007803d0f861f1c46c82c9004222aa01ec01720aa003c2e2806720bd009600b8047002e0094047403985ce06ca012c1b1001e171400b8025002639d42aa855b15c600e404085ea8073004408b40258362003c2e2802520be0b1c0d940279e560212007c027001e009449f400f804e003c49f4027804e016c4a14027811624fc31b8055036213fc01c802700d6235c2ad8ae3115203b407240398c820142018c08d001f003c00b88ab05d2030c46c805905ee03cc018400f801e030c7de808f12a2236445581030c663b54174896b00e21c24041893b0cda04a44b0874505ee03b41c04025802e00144a94017957e00f2007c00500923ef40234005801e00a427f803f002e013c1b6805505a200941308005020a0132012c00f008d005e0078abf008d003e0078abf12a200940478025002e003c0d885dd00723fe4009806a8073177407f8ae30026156c0354025957e003a00bc00f157e023c01c870b0e7a005c0124039836238b2012c00f0c621774443870d0e4a2afc012855b042600e2012cabf0bba169c30480130a49003e0d88631001e237c04288d911b6130c7ca870b0e7a00947578609203100962b182f70c62015c2ad8133113a04047b6802511a9003e0438241004e003c01e8060801f010401e805712760b440828231001e01b2020c8ab007b0b7403f40278c62009a019c01f050500c600f8124805708cc7e5401f8046007a013c1b101710086094862f0041001601380051f7a0112002c05d012a) (ReplayFast.packedGroup 2 0xae007c01180071f7e000c00e8000800700746f6820f000e3efc0068009000608c44b585eb045a02fc168809105820a8c10b840b0056006400a80050b0201a400880790149001e017801d05060ba4107804b0266000c02f8091045a083c0068003017e128c14182d104fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23775 : (runProg 6 (evenMask 217) (s23775,get4 s23775 0) p23775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h46 h68 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23775 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4516 u32 32) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z977,(R Z6046 u88 88),Z977,Z977⟩,⟨Z2230,(R Z6909 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3234 63),(R (R Z7830 u40 40) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4849 u32 32) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z6178 u82 82) u88 88),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2538 113),(R Z7138 u40 40),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩,⟨⟨(R u90 Z505 90),(R Z5211 u32 32),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6374 u40 40) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2775 u22 22),(R Z7340 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3739⟩,⟨⟨(R u15 Z735 15),(R (R Z5653 u32 32) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2025,(R Z6576 u40 40),Z2025,Z2025⟩,⟨(R u90 Z3011 90),(R Z7629 u46 46),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R Z4080 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1058 86),(R Z6074 u40 40),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2338,(R Z6974 u92 92),Z2338,Z2338⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z4911 u76 76) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1402,(R Z6212 u82 82),Z1402,Z1402⟩,⟨(R u113 Z2575 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3553⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z5273 u100 100) u112 112),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6434 u46 46),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2859,(R Z7491 u88 88),Z2859,Z2859⟩,Z3813⟩,⟨⟨(R u79 Z755 79),(R (R Z5715 u32 32) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2107,(R Z6622 u118 118),Z2107,Z2107⟩,⟨Z3071,(R (R (R Z7671 u40 40) u92 92) u118 118),Z3071,Z3071⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4708,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1176 u88 88),Z6106,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7020 u40 40) u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u68 Z380 68),(R (R Z5010 u32 32) u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1495,Z6254,Z1495,Z1495⟩,⟨Z2647,(R (R (R Z7231 u40 40) u82 82) u92 92),Z2647,Z2647⟩,Z3602⟩,⟨⟨Z669,Z5451,Z669,Z669⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R Z6490 u92 92),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2926 49),(R (R Z7535 u46 46) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5750 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2136,(R Z6652 u40 40),Z2136,Z2136⟩,⟨Z3124,(R Z7748 u40 40),Z3124,Z3124⟩,Z4324⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z4750 u76 76),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1260 u26 26),(R Z6144 u40 40),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R Z7085 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3418⟩,⟨⟨(R u65 Z446 65),(R Z5116 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1539 90),Z6311,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2696 u100 100),(R (R Z7270 u82 82) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3672⟩,⟨⟨Z710,(R Z5587 u32 32),Z710,Z710⟩,⟨(R u38 Z1931 38),Z6546,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2976,Z7589,Z2976,Z2976⟩,Z4004⟩,⟨⟨Z948,(R Z5859 u112 112),Z948,Z948⟩,⟨(R u108 Z2175 108),(R Z6698 u46 46),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3188,(R (R Z7799 u40 40) u46 46),Z3188,Z3188⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4532 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z6054 u92 92),Z985,Z985⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R Z6915 u82 82) u118 118),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z7838 u46 46) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z275,(R Z4854 u32 32),Z275,Z275⟩,⟨Z1345,(R (R Z6186 u82 82) u92 92),Z1345,Z1345⟩,⟨(R u49 Z2542 49),Z7151,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3500⟩,⟨⟨(R u15 Z517 15),(R Z5236 u32 32),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6388 u46 46) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7380 u40 40),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3759⟩,⟨⟨(R u79 Z742 79),(R Z5661 u32 32),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2066,(R Z6588 u46 46),Z2066,Z2066⟩,⟨(R u63 Z3025 63),(R Z7644 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6080,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2343,(R Z6994 u40 40),Z2343,Z2343⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z334 79),(R Z4954 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6222 u82 82),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u49 Z2597 49),(R Z7185 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3561⟩,⟨⟨(R u15 Z621 15),(R Z5288 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z6442 u118 118),Z1765,Z1765⟩,⟨(R Z2884 u40 40),(R (R Z7503 u88 88) u92 92),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3829⟩,⟨⟨(R u15 Z760 15),(R Z5731 u32 32),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2112,(R Z6630 u40 40),Z2112,Z2112⟩,⟨(R Z3094 u44 44),(R (R Z7687 u92 92) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4172⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4724,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1188,Z6118,Z1188,Z1188⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7032 u46 46) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨(R u68 Z392 68),(R (R Z5020 u76 76) u100 100),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1510,Z6271,Z1510,Z1510⟩,⟨Z2667,(R (R (R Z7236 u82 82) u92 92) u118 118),Z2667,Z2667⟩,Z3633⟩,⟨⟨Z688,(R Z5457 u32 32),Z688,Z688⟩,⟨(R u38 Z1873 38),Z6496,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2943 113),(R (R Z7546 u40 40) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5779 u100 100) u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2156,Z6662,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z7753 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4328 u32 32)⟩⟩,⟨⟨⟨Z194,(R Z4774 u100 100),Z194,Z194⟩,⟨(R u90 Z1267 90),(R Z6154 u46 46),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2526 113),Z7097,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3439⟩,⟨⟨(R u65 Z452 65),(R Z5140 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6334 u46 46),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2700,(R (R Z7279 u46 46) u82 82),Z2700,Z2700⟩,Z3684⟩,⟨⟨Z715,(R Z5601 u32 32),Z715,Z715⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6555 u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R Z2988 u26 26),Z7594,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z4024⟩,⟨⟨Z952,Z5891,Z952,Z952⟩,⟨Z2179,(R Z6703 u118 118),Z2179,Z2179⟩,⟨(R Z3201 u46 46),(R Z7804 u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4542 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6063,Z1023,Z1023⟩,⟨Z2295,(R Z6949 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z7852 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4858 u32 32),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1366,(R Z6198 u82 82),Z1366,Z1366⟩,⟨(R u49 Z2546 49),(R Z7157 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3524⟩,⟨⟨(R u79 Z550 79),(R (R Z5258 u32 32) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6400 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2840 127),Z7413,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨(R u79 Z746 79),(R Z5670 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6596 u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3050 127),(R (R Z7650 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4676,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z6090,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2380,(R Z7002 u40 40),Z2380,Z2380⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z346 79),(R Z4983 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1468,(R Z6230 u82 82),Z1468,Z1468⟩,⟨(R u113 Z2622 113),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩,⟨⟨(R u79 Z646 79),(R Z5309 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1786,(R (R Z6466 u40 40) u92 92),Z1786,Z1786⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7510 u88 88) u92 92) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3842⟩,⟨⟨(R u15 Z767 15),(R Z5737 u32 32),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2121,(R (R Z6639 u40 40) u46 46),Z2121,Z2121⟩,⟨Z3099,(R Z7708 u46 46),Z3099,Z3099⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4736 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6131,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7043 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3325⟩,⟨⟨Z406,(R Z5062 u32 32),Z406,Z406⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6283,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2678,(R (R Z7253 u46 46) u82 82),Z2678,Z2678⟩,Z3642⟩,⟨⟨(R Z696 u46 46),(R Z5462 u32 32),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1911,Z6522,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R Z7551 u40 40) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5785 u100 100) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u108 Z2164 108),(R Z6668 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3162 127),(R Z7766 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4803 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,Z6159,Z1287,Z1287⟩,⟨(R u113 Z2530 113),(R (R Z7111 u40 40) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨Z470,(R Z5145 u32 32),Z470,Z470⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6344 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨Z720,(R Z5605 u32 32),Z720,Z720⟩,⟨(R Z2002 u40 40),(R Z6563 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z2995 90),(R Z7608 u46 46),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4040⟩,⟨⟨Z966,Z6032,Z966,Z966⟩,⟨Z2189,(R Z6712 u118 118),Z2189,Z2189⟩,⟨Z3215,(R Z7815 u118 118),Z3215,Z3215⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4551 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1051 86),Z6070,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,(R (R Z6957 u88 88) u118 118),Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z305 15),(R Z4867 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1388 u92 92),(R (R Z6207 u40 40) u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2550 49),(R Z7169 u46 46),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3546⟩,⟨⟨(R u79 Z557 79),(R (R Z5264 u32 32) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z6414,Z1712,Z1712⟩,⟨(R u127 Z2849 127),(R Z7446 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩,⟨⟨(R u79 Z750 79),(R (R Z5710 u32 32) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,Z6607,Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R (R Z7663 u46 46) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1153,Z6098,Z1153,Z1153⟩,⟨(R (R Z2395 u102 102) u112 112),Z7015,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R (R Z5005 u32 32) u76 76),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1481,(R Z6238 u88 88),Z1481,Z1481⟩,⟨(R u113 Z2633 113),(R (R Z7223 u46 46) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u79 Z657 79),Z5436,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R (R Z6478 u46 46) u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2912,(R (R Z7527 u46 46) u88 88),Z2912,Z2912⟩,Z3854⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5742 u32 32),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2131,(R Z6644 u40 40),Z2131,Z2131⟩,⟨(R u108 Z3109 108),(R Z7741 u40 40),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4741 u76 76) u100 100),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z6139,Z1235,Z1235⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z7052 u82 82),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R Z5091 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1535 86),(R Z6294 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2686,(R (R Z7258 u40 40) u82 82),Z2686,Z2686⟩,Z3654⟩,⟨⟨Z704,(R Z5471 u100 100),Z704,Z704⟩,⟨(R Z1920 u102 102),Z6539,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2961,(R (R (R Z7562 u46 46) u88 88) u118 118),Z2961,Z2961⟩,(R Z3976 u76 76)⟩,⟨⟨Z938,(R Z5832 u112 112),Z938,Z938⟩,⟨Z2168,(R Z6691 u46 46),Z2168,Z2168⟩,⟨(R u127 Z3166 127),(R Z7781 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4428 u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4827 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1333 90),Z6166,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2534 113),(R Z7130 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u90 Z491 90),(R Z5154 u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6354 u88 88) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z7317 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u15 Z728 15),(R Z5614 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2009,Z6568,Z2009,Z2009⟩,⟨(R u90 Z3006 90),(R Z7617 u40 40),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4064 u76 76)⟩,⟨⟨Z971,Z6040,Z971,Z971⟩,⟨(R u108 Z2218 108),Z6900,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3227 u118 118),(R (R Z7821 u40 40) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4524 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z6050,Z979,Z979⟩,⟨Z2241,(R (R Z6910 u40 40) u82 82),Z2241,Z2241⟩,⟨(R u63 Z3235 63),(R Z7831 u40 40),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z247,(R Z4851 u32 32),Z247,Z247⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z6182 u82 82),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u113 Z2539 113),(R Z7141 u46 46),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3495⟩,⟨⟨(R Z507 u76 76),(R Z5212 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1656 u88 88),(R Z6378 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2806,(R Z7355 u40 40),Z2806,Z2806⟩,Z3741⟩,⟨⟨(R u15 Z736 15),(R Z5656 u32 32),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2027,Z6578,Z2027,Z2027⟩,⟨Z3012,Z7631,Z3012,Z3012⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4636 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1059 86),(R Z6075 u40 40),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2340,(R (R Z6975 u40 40) u92 92),Z2340,Z2340⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4926 u32 32) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,(R (R Z6218 u46 46) u82 82),Z1403,Z1403⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7178 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3555⟩,⟨⟨(R Z588 u44 44),(R Z5274 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6436 u46 46),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2872,(R (R Z7494 u40 40) u88 88),Z2872,Z2872⟩,Z3816⟩,⟨⟨(R u79 Z757 79),(R (R Z5716 u32 32) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,(R Z6623 u118 118),Z2108,Z2108⟩,⟨Z3084,(R Z7675 u92 92),Z3084,Z3084⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4712 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1177 u88 88),Z6107,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2401,(R Z7021 u40 40),Z2401,Z2401⟩,(R u127 Z3299 127)⟩,⟨⟨Z383,(R (R Z5011 u32 32) u76 76),Z383,Z383⟩,⟨Z1496,Z6262,Z1496,Z1496⟩,⟨Z2664,(R (R Z7232 u82 82) u92 92),Z2664,Z2664⟩,Z3613⟩,⟨⟨Z671,Z5453,Z671,Z671⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z6492 u92 92),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2930 49),(R (R Z7539 u40 40) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5751 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,(R Z6658 u46 46),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R (R Z7750 u40 40) u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4325 u32 32)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4753,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u90 Z1262 90),Z6146,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2518 49),(R (R Z7088 u40 40) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u65 Z447 65),(R Z5117 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1541 86),Z6314,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2697 u100 100),(R (R (R Z7274 u40 40) u46 46) u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3680⟩,⟨⟨Z712,(R Z5588 u100 100),Z712,Z712⟩,⟨(R u38 Z1934 38),Z6547,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2977,(R Z7590 u40 40),Z2977,Z2977⟩,(R Z4006 u32 32)⟩,⟨⟨Z949,(R Z5864 u112 112),Z949,Z949⟩,⟨(R u108 Z2176 108),(R Z6699 u46 46),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3195,(R Z7800 u40 40),Z3195,Z3195⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4536 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,Z6058,Z988,Z988⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6925 u40 40),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3242 63),(R Z7842 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4855 u32 32) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1355,(R Z6190 u82 82),Z1355,Z1355⟩,⟨(R u49 Z2543 49),(R (R Z7154 u40 40) u46 46),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3505⟩,⟨⟨(R u15 Z518 15),Z5244,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6390 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7381 u40 40) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨(R u79 Z743 79),(R Z5662 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6591,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3037 63),(R (R Z7645 u40 40) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4660 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z6086 u46 46),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2344,(R Z6997 u46 46),Z2344,Z2344⟩,Z3264⟩,⟨⟨(R u79 Z335 79),(R (R Z4955 u32 32) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,(R Z6223 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R (R Z7195 u40 40) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨(R u15 Z622 15),Z5293,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R Z6454 u92 92),Z1770,Z1770⟩,⟨Z2891,(R (R Z7504 u88 88) u92 92),Z2891,Z2891⟩,Z3830⟩,⟨⟨(R u15 Z762 15),(R (R Z5734 u32 32) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2113,(R Z6631 u40 40),Z2113,Z2113⟩,⟨(R Z3095 u44 44),Z7689,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4728,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1189,(R Z6122 u92 92),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7033 u46 46),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3320⟩,⟨⟨Z394,(R Z5040 u76 76),Z394,Z394⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z6278 u46 46),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2669,(R Z7249 u82 82),Z2669,Z2669⟩,Z3637⟩,⟨⟨(R Z693 u46 46),(R Z5458 u32 32),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u38 Z1879 38),(R Z6507 u40 40),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7548 u40 40) u46 46) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5781 u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6663,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3152 127),(R Z7755 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4800,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1268 90),(R Z6155 u46 46),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2527 113),(R Z7103 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨Z455,(R Z5141 u32 32),Z455,Z455⟩,⟨(R u90 Z1545 90),(R Z6336 u46 46),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2706 49),(R Z7280 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩,⟨⟨Z716,(R Z5602 u32 32),Z716,Z716⟩,⟨Z1977,(R Z6556 u46 46),Z1977,Z1977⟩,⟨(R Z2989 u26 26),Z7596,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4028⟩,⟨⟨Z961,(R Z5938 u46 46),Z961,Z961⟩,⟨Z2180,Z6706,Z2180,Z2180⟩,⟨(R Z3203 u46 46),(R Z7812 u46 46),(R Z3203 u46 46),(R Z3203 u46 46)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4544 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,Z6064,Z1037,Z1037⟩,⟨Z2312,(R Z6951 u88 88),Z2312,Z2312⟩,(R u127 Z3250 127)⟩,⟨⟨(R u86 Z290 86),(R (R Z4864 u100 100) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1381,(R Z6202 u82 82),Z1381,Z1381⟩,⟨(R u49 Z2547 49),(R Z7159 u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3525⟩,⟨⟨(R u79 Z551 79),(R Z5260 u32 32),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6402 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7419 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩,⟨⟨(R u79 Z747 79),(R Z5683 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6598,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3051 127),(R (R Z7653 u40 40) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4680 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R Z6094 u118 118),Z1129,Z1129⟩,⟨Z2381,(R Z7009 u40 40),Z2381,Z2381⟩,(R u63 Z3269 63)⟩,⟨⟨Z353,(R (R Z4991 u32 32) u76 76),Z353,Z353⟩,⟨Z1470,(R Z6231 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3582⟩,⟨⟨(R u79 Z647 79),Z5310,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R (R Z6467 u40 40) u92 92),Z1789,Z1789⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7523 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3847⟩,⟨⟨(R u79 Z786 79),(R (R Z5739 u32 32) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2125,(R (R Z6640 u40 40) u46 46),Z2125,Z2125⟩,⟨(R u108 Z3100 108),(R Z7710 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4738 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6132,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z7046 u40 40) u82 82),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3335⟩,⟨⟨(R u1 Z414 1),(R Z5063 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1532 90),(R Z6286 u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2680,(R Z7254 u82 82),Z2680,Z2680⟩,Z3644⟩,⟨⟨(R Z697 u46 46),(R Z5463 u32 32),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1912,Z6534,Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R (R Z7553 u46 46) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨Z917,(R Z5786 u100 100),Z917,Z917⟩,⟨(R u108 Z2165 108),Z6670,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3163 127),(R Z7768 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1320 90),(R Z6162 u118 118),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2531 113),(R (R Z7114 u46 46) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨Z472,(R Z5146 u32 32),Z472,Z472⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6346,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩,⟨⟨Z721,(R Z5606 u32 32),Z721,Z721⟩,⟨Z2004,(R Z6564 u118 118),Z2004,Z2004⟩,⟨(R u90 Z2998 90),Z7611,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4044⟩,⟨⟨Z967,(R Z6034 u82 82),Z967,Z967⟩,⟨(R Z2212 u44 44),(R Z6889 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3219,(R Z7817 u118 118),Z3219,Z3219⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4552 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1052 86),Z6071,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2329,(R Z6964 u40 40),Z2329,Z2329⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z308 15),(R Z4890 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u92 92),(R (R Z6208 u40 40) u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2551 49),Z7171,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3547⟩,⟨⟨(R Z562 u76 76),(R Z5265 u32 32),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1723 38),(R Z6422 u40 40),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 Z2850 127),(R (R Z7472 u40 40) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩,⟨⟨(R u79 Z751 79),(R (R Z5712 u32 32) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2086,(R Z6615 u46 46),Z2086,Z2086⟩,⟨(R u127 Z3062 127),(R (R Z7665 u92 92) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4696 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z6099,Z1155,Z1155⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7016 u40 40),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z377 u40 40),(R (R Z5007 u32 32) u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1482,Z6242,Z1482,Z1482⟩,⟨(R u113 Z2634 113),(R Z7226 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩,⟨⟨(R u79 Z658 79),(R Z5443 u32 32),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),(R Z6482 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2917 49),(R (R Z7529 u88 88) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5747 u32 32) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2133,(R (R Z6647 u40 40) u118 118),Z2133,Z2133⟩,⟨(R u108 Z3111 108),(R Z7744 u46 46),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4244⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4747 u76 76) u112 112),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1248,Z6140,Z1248,Z1248⟩,⟨(R (R Z2479 u40 40) u44 44),Z7067,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3399⟩,⟨⟨(R u65 Z437 65),(R Z5092 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1536,Z6298,Z1536,Z1536⟩,⟨Z2688,(R (R Z7265 u40 40) u82 82),Z2688,Z2688⟩,Z3656⟩,⟨⟨Z706,(R Z5472 u100 100),Z706,Z706⟩,⟨(R Z1922 u102 102),(R Z6542 u40 40),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,(R (R Z7566 u88 88) u118 118),Z2965,Z2965⟩,Z3980⟩,⟨⟨Z939,(R Z5843 u112 112),Z939,Z939⟩,⟨Z2169,(R (R Z6694 u46 46) u118 118),Z2169,Z2169⟩,⟨Z3175,(R Z7791 u46 46),Z3175,Z3175⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4828 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6168,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u113 Z2535 113),(R Z7133 u46 46),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u90 Z495 90),(R Z5155 u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2756 38),Z7322,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3733⟩,⟨⟨(R u15 Z730 15),(R Z5616 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2015,Z6570,Z2015,Z2015⟩,⟨(R u90 Z3007 90),(R Z7619 u46 46),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z4072 u76 76)⟩,⟨⟨Z972,Z6042,Z972,Z972⟩,⟨(R u108 Z2219 108),(R Z6901 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3228 u118 118),(R (R Z7827 u40 40) u46 46),(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4527 u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,Z6051,Z981,Z981⟩,⟨(R u108 Z2271 108),(R (R Z6913 u46 46) u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3237 63),(R (R Z7832 u40 40) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z249,(R Z4852 u32 32),Z249,Z249⟩,⟨Z1341,(R Z6183 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2540 113),Z7144,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨Z512,(R Z5218 u112 112),Z512,Z512⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6380 u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R u15 Z737 15),(R (R Z5659 u32 32) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2028,Z6579,Z2028,Z2028⟩,⟨Z3018,(R Z7632 u118 118),Z3018,Z3018⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z35,Z4644,Z35,Z35⟩,⟨Z1075,Z6078,Z1075,Z1075⟩,⟨Z2341,(R Z6979 u92 92),Z2341,Z2341⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z328 79),(R Z4934 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R (R Z6219 u46 46) u82 82),Z1404,Z1404⟩,⟨Z2594,(R Z7180 u82 82),Z2594,Z2594⟩,Z3559⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z5276 u100 100),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1762 u100 100),Z6438,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2880 u40 40),(R Z7500 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3823⟩,⟨⟨Z758,(R (R Z5728 u32 32) u112 112),Z758,Z758⟩,⟨Z2109,(R Z6624 u118 118),Z2109,Z2109⟩,⟨Z3086,(R (R Z7682 u46 46) u92 92),Z3086,Z3086⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4716 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),Z6110,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7023 u46 46),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u68 Z386 68),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1497,(R Z6267 u40 40),Z1497,Z1497⟩,⟨Z2665,(R (R (R Z7234 u46 46) u82 82) u92 92),Z2665,Z2665⟩,Z3620⟩,⟨⟨Z676,(R (R Z5454 u32 32) u100 100),Z676,Z676⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z6494,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z7542 u46 46) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5752 u32 32),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2145,(R Z6659 u46 46),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z7751 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4326 u32 32)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R Z4757 u32 32),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u90 Z1264 90),Z6147,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2524 49),(R Z7089 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨(R u65 Z449 65),(R Z5127 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1542,(R Z6322 u40 40),Z1542,Z1542⟩,⟨(R Z2698 u100 100),(R (R Z7275 u40 40) u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3682⟩,⟨⟨Z713,(R (R Z5598 u32 32) u100 100),Z713,Z713⟩,⟨(R u38 Z1943 38),Z6548,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2986,Z7591,Z2986,Z2986⟩,(R Z4008 u32 32)⟩,⟨⟨Z950,(R Z5869 u112 112),Z950,Z950⟩,⟨(R u108 Z2177 108),(R Z6700 u46 46),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3198 u46 46),(R (R Z7801 u40 40) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4538 u32 32) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z6059,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6929,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7850 u46 46),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4856 u32 32),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1356,(R Z6194 u82 82),Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R Z7155 u40 40),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨(R u15 Z519 15),(R Z5247 u32 32),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6395 u88 88) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7382 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨(R u79 Z744 79),(R (R Z5668 u100 100) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6594 u118 118),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3045 127),(R (R Z7648 u46 46) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4664,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z6087 u46 46),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2345,Z6998,Z2345,Z2345⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4956 u76 76) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,(R (R Z6226 u82 82) u118 118),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨(R u15 Z634 15),(R Z5307 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z6459 u92 92),Z1783,Z1783⟩,⟨Z2902,(R (R (R Z7505 u40 40) u88 88) u92 92),Z2902,Z2902⟩,Z3831⟩,⟨⟨(R u15 Z763 15),(R Z5735 u32 32),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2116,(R Z6632 u40 40),Z2116,Z2116⟩,⟨(R Z3096 u44 44),(R Z7693 u46 46),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4180⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1192,Z6126,Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7034 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3323⟩,⟨⟨(R u68 Z397 68),(R (R Z5047 u76 76) u112 112),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u90 Z1527 90),(R Z6279 u46 46),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2670,(R (R Z7250 u40 40) u82 82),Z2670,Z2670⟩,Z3639⟩,⟨⟨(R Z694 u46 46),(R (R Z5460 u32 32) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u38 Z1880 38),(R Z6518 u46 46),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2947 113),(R (R Z7549 u40 40) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩,⟨⟨(R Z887 u22 22),(R (R Z5783 u100 100) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6666 u118 118),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3153 127),(R Z7763 u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4801,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1271 90),(R Z6156 u46 46),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2528 113),Z7106,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨Z459,(R Z5142 u32 32),Z459,Z459⟩,⟨(R u86 Z1546 86),Z6338,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2707 49),(R (R Z7287 u46 46) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3699⟩,⟨⟨Z717,(R Z5603 u32 32),Z717,Z717⟩,⟨Z1989,Z6558,Z1989,Z1989⟩,⟨(R Z2990 u26 26),(R Z7601 u46 46),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4032⟩,⟨⟨Z964,Z6030,Z964,Z964⟩,⟨Z2182,(R Z6710 u118 118),Z2182,Z2182⟩,⟨Z3209,(R (R Z7813 u46 46) u118 118),Z3209,Z3209⟩,(R Z4472 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4546 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),Z6066,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2318 u46 46),(R (R Z6952 u40 40) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z295 u102 102),(R Z4865 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1382,(R Z6203 u82 82),Z1382,Z1382⟩,⟨(R u49 Z2548 49),(R Z7167 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3536⟩,⟨⟨(R u79 Z555 79),(R Z5261 u32 32),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6410,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),Z7422,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨(R u79 Z748 79),(R Z5698 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6603 u40 40),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3056 127),(R (R Z7656 u46 46) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1130,(R Z6095 u118 118),Z1130,Z1130⟩,⟨Z2384,(R Z7012 u46 46),Z2384,Z2384⟩,(R u63 Z3270 63)⟩,⟨⟨Z356,(R (R Z4992 u76 76) u100 100),Z356,Z356⟩,⟨Z1471,(R Z6232 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3585⟩,⟨⟨(R u79 Z648 79),(R Z5432 u32 32),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R Z6470 u92 92),Z1791,Z1791⟩,⟨(R Z2910 u88 88),(R (R Z7524 u40 40) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3848⟩,⟨⟨(R u79 Z787 79),(R Z5740 u32 32),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2128,(R Z6642 u40 40),Z2128,Z2128⟩,⟨(R u108 Z3105 108),(R Z7734 u40 40),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4212 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4739 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1205 u22 22),Z6134,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z7049 u46 46) u82 82),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3341⟩,⟨⟨(R u1 Z415 1),Z5089,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1533 90),(R Z6288 u118 118),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2682,(R (R Z7255 u82 82) u118 118),Z2682,Z2682⟩,Z3647⟩,⟨⟨Z702,(R (R Z5469 u100 100) u112 112),Z702,Z702⟩,⟨(R Z1918 u102 102),Z6535,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7556 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩,⟨⟨Z934,(R Z5787 u100 100),Z934,Z934⟩,⟨(R u108 Z2166 108),Z6671,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3164 127),(R (R Z7778 u40 40) u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1321 90),(R Z6163 u118 118),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2532 113),(R (R Z7116 u92 92) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨(R Z483 u26 26),(R Z5147 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7308 u88 88) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3710⟩,⟨⟨Z722,(R Z5607 u32 32),Z722,Z722⟩,⟨Z2006,Z6566,Z2006,Z2006⟩,⟨(R u90 Z3001 90),(R Z7612 u40 40),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4048⟩,⟨⟨Z969,(R Z6035 u82 82),Z969,Z969⟩,⟨(R Z2214 u44 44),(R Z6894 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3222,(R (R Z7819 u40 40) u46 46),Z3222,Z3222⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4576 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1053 86),Z6072,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2330,Z6970,Z2330,Z2330⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z309 15),(R Z4906 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R Z6210 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2569 113),(R Z7172 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3548⟩,⟨⟨Z568,(R Z5266 u32 32),Z568,Z568⟩,⟨Z1736,(R Z6423 u40 40),Z1736,Z1736⟩,⟨(R u127 Z2852 127),(R Z7473 u40 40),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3793⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5713 u32 32) u100 100) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2104,(R Z6616 u46 46),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R (R (R Z7669 u40 40) u46 46) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4146 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4700,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z6100,Z1167,Z1167⟩,⟨(R Z2397 u112 112),(R (R Z7018 u40 40) u46 46),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R (R (R Z5008 u32 32) u76 76) u112 112),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1490,(R Z6246 u92 92),Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨(R u79 Z659 79),(R Z5444 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),(R (R Z6486 u92 92) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),(R Z7530 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5748 u32 32) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2134,(R Z6650 u40 40),Z2134,Z2134⟩,⟨(R u108 Z3114 108),Z7745,(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4248⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z4748 u76 76),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1256 u26 26),(R Z6142 u40 40),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2509 49),Z7081,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨(R u65 Z440 65),Z5099,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6302 u92 92),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2691,(R (R Z7268 u46 46) u82 82),Z2691,Z2691⟩,Z3658⟩,⟨⟨Z708,(R Z5484 u112 112),Z708,Z708⟩,⟨Z1923,(R Z6543 u40 40),Z1923,Z1923⟩,⟨Z2966,(R Z7568 u92 92),Z2966,Z2966⟩,Z3992⟩,⟨⟨Z940,(R Z5853 u112 112),Z940,Z940⟩,⟨(R u108 Z2173 108),(R (R Z6695 u46 46) u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3177,(R (R Z7792 u46 46) u118 118),Z3177,Z3177⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4838 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6170 u82 82),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2536 113),Z7134,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨(R u90 Z502 90),(R Z5179 u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2761 38),Z7331,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3735⟩,⟨⟨(R u15 Z731 15),(R Z5643 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2016,(R Z6574 u40 40),Z2016,Z2016⟩,⟨(R u90 Z3009 90),Z7622,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4076 u76 76)⟩,⟨⟨Z974,Z6043,Z974,Z974⟩,⟨(R u108 Z2223 108),(R (R Z6905 u82 82) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3229 u118 118),(R (R (R Z7828 u40 40) u46 46) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4528 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,Z6052,Z983,Z983⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z6914 u82 82),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7837 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4853 u32 32),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1343,(R Z6184 u82 82),Z1343,Z1343⟩,⟨Z2541,(R Z7148 u46 46),Z2541,Z2541⟩,Z3498⟩,⟨⟨(R u15 Z513 15),Z5219,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1659,(R (R Z6386 u46 46) u88 88),Z1659,Z1659⟩,⟨(R u63 Z2815 63),Z7374,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨(R u15 Z741 15),(R Z5660 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2029,(R Z6587 u46 46),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R (R Z7636 u40 40) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),Z6079,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2342,(R (R Z6980 u92 92) u118 118),Z2342,Z2342⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z331 79),(R Z4953 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1414,(R (R Z6220 u46 46) u82 82),Z1414,Z1414⟩,⟨(R u49 Z2595 49),(R (R Z7181 u40 40) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3560⟩,⟨⟨Z618,Z5285,Z618,Z618⟩,⟨(R Z1763 u102 102),Z6439,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2883 u40 40),(R (R Z7502 u88 88) u92 92),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3828⟩,⟨⟨(R u15 Z759 15),(R Z5730 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2110,Z6627,Z2110,Z2110⟩,⟨(R Z3092 u44 44),(R (R Z7685 u92 92) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4720 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1180 u88 88),(R Z6114 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7031 u46 46),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨(R u68 Z390 68),(R (R Z5018 u76 76) u100 100),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨Z2666,(R (R Z7235 u82 82) u92 92),Z2666,Z2666⟩,Z3632⟩,⟨⟨Z677,(R Z5456 u32 32),Z677,Z677⟩,⟨Z1871,Z6495,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5770 u100 100) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2146,(R Z6660 u46 46),Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R (R Z7752 u40 40) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4327 u32 32)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R Z4758 u100 100),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u90 Z1265 90),Z6148,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2525 113),(R Z7094 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u65 Z450 65),(R (R Z5138 u32 32) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6326,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2699 u100 100),(R (R (R Z7276 u40 40) u82 82) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3683⟩,⟨⟨Z714,(R Z5600 u32 32),Z714,Z714⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6554 u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R Z2987 u26 26),(R Z7593 u46 46),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4020⟩,⟨⟨Z951,(R Z5870 u112 112),Z951,Z951⟩,⟨(R u108 Z2178 108),(R Z6702 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3200 u46 46),(R Z7802 u40 40),(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4540 u32 32) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z6062,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R Z6947 u88 88) u92 92),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z7851 u46 46) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4857 u32 32),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1364,(R Z6195 u82 82),Z1364,Z1364⟩,⟨(R u49 Z2545 49),(R (R Z7156 u40 40) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3519⟩,⟨⟨(R u15 Z531 15),(R Z5248 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6398 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),(R Z7397 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩,⟨⟨(R u79 Z745 79),(R Z5669 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6595 u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3049 127),(R Z7649 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6088 u46 46),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2347,Z7000,Z2347,Z2347⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4980 u32 32) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,(R (R Z6227 u82 82) u118 118),Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨(R u79 Z645 79),(R Z5308 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1785,(R Z6462 u92 92),Z1785,Z1785⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7509 u88 88) u92 92),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3832⟩,⟨⟨(R u15 Z765 15),(R Z5736 u32 32),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2119,(R (R Z6638 u40 40) u46 46),Z2119,Z2119⟩,⟨(R Z3097 u44 44),(R Z7695 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4733 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z6130,Z1201,Z1201⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R Z403 u88 88),(R (R Z5053 u76 76) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u86 Z1528 86),Z6282,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2671,(R Z7251 u82 82),Z2671,Z2671⟩,Z3641⟩,⟨⟨(R Z695 u46 46),(R Z5461 u32 32),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1897,(R Z6520 u46 46),Z1897,Z1897⟩,⟨(R u113 Z2952 113),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩,⟨⟨(R Z888 u26 26),(R (R Z5784 u100 100) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u108 Z2163 108),(R Z6667 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3154 127),(R (R Z7764 u46 46) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4802 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,Z6158,Z1280,Z1280⟩,⟨(R u113 Z2529 113),(R Z7108 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨Z460,(R (R Z5144 u32 32) u112 112),Z460,Z460⟩,⟨Z1553,(R Z6342 u118 118),Z1553,Z1553⟩,⟨(R u49 Z2719 49),(R (R (R Z7288 u46 46) u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨Z718,(R (R Z5604 u32 32) u112 112),Z718,Z718⟩,⟨(R Z2001 u40 40),(R Z6562 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2991 u26 26),Z7604,(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4036 u112 112)⟩,⟨⟨Z965,Z6031,Z965,Z965⟩,⟨Z2187,(R Z6711 u118 118),Z2187,Z2187⟩,⟨Z3213,(R Z7814 u46 46),Z3213,Z3213⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4548 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),Z6068,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2319 u46 46),(R (R Z6955 u46 46) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3252 127)⟩,⟨⟨Z300,(R Z4866 u100 100),Z300,Z300⟩,⟨Z1387,(R (R Z6206 u40 40) u82 82),Z1387,Z1387⟩,⟨(R u49 Z2549 49),(R (R Z7168 u46 46) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3545⟩,⟨⟨(R u79 Z556 79),(R Z5262 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6412,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2847 127),(R (R Z7427 u40 40) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩,⟨⟨(R u79 Z749 79),Z5707,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R (R Z7660 u40 40) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4124⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4688,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R Z6096 u118 118),Z1132,Z1132⟩,⟨Z2393,Z7013,Z2393,Z2393⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R (R Z5002 u32 32) u76 76) u100 100),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1478,Z6234,Z1478,Z1478⟩,⟨(R u113 Z2632 113),(R Z7217 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u79 Z656 79),(R Z5433 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),(R Z6472 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7525 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3849⟩,⟨⟨(R u79 Z792 79),(R Z5741 u32 32),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2130,(R Z6643 u40 40),Z2130,Z2130⟩,⟨Z3108,Z7740,Z3108,Z3108⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4740 u32 32) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6138,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z7050 u82 82),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3392⟩,⟨⟨(R u1 Z426 1),Z5090,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1534 86),Z6290,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2684,(R Z7256 u82 82),Z2684,Z2684⟩,Z3651⟩,⟨⟨Z703,(R Z5470 u100 100),Z703,Z703⟩,⟨(R Z1919 u102 102),Z6538,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z7561 u46 46) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3922⟩,⟨⟨Z935,(R Z5788 u100 100),Z935,Z935⟩,⟨Z2167,(R Z6690 u46 46),Z2167,Z2167⟩,⟨(R u127 Z3165 127),(R (R Z7780 u40 40) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4812,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1324 90),(R Z6164 u118 118),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2533 113),(R Z7117 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨(R Z484 u26 26),(R (R Z5153 u100 100) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6352 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z7313 u40 40) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨Z723,(R (R Z5613 u100 100) u112 112),Z723,Z723⟩,⟨Z2007,Z6567,Z2007,Z2007⟩,⟨(R u90 Z3004 90),(R (R Z7614 u40 40) u46 46),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4052 u76 76)⟩,⟨⟨Z970,Z6038,Z970,Z970⟩,⟨(R u108 Z2217 108),(R Z6897 u46 46),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3225 u118 118),(R Z7820 u40 40),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4500 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4624,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1057 86),(R Z6073 u40 40),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2331,(R Z6972 u92 92),Z2331,Z2331⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z314 15),(R (R Z4910 u32 32) u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1392 u92 92),(R Z6211 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2570 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3550⟩,⟨⟨Z577,(R Z5267 u32 32),Z577,Z577⟩,⟨(R (R Z1759 u100 100) u102 102),Z6426,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2855,(R Z7488 u118 118),Z2855,Z2855⟩,Z3794⟩,⟨⟨(R u79 Z754 79),(R (R Z5714 u32 32) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2105,Z6618,Z2105,Z2105⟩,⟨Z3068,(R (R Z7670 u40 40) u92 92),Z3068,Z3068⟩,(R Z4148 u32 32)⟩⟩,⟨⟨⟨Z88,Z4704,Z88,Z88⟩,⟨Z1168,(R Z6102 u82 82),Z1168,Z1168⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7019 u40 40),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z379 u4 4) u40 40),(R (R Z5009 u32 32) u76 76),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1494,Z6250,Z1494,Z1494⟩,⟨(R u113 Z2636 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩,⟨⟨(R u79 Z660 79),(R Z5450 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R (R Z6487 u92 92) u118 118),Z1821,Z1821⟩,⟨(R u49 Z2921 49),(R (R Z7532 u40 40) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5749 u32 32) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,(R Z6651 u40 40),Z2135,Z2135⟩,⟨(R Z3119 u92 92),Z7747,(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4320⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z4749 u76 76),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R Z1259 u26 26),(R Z6143 u40 40),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z7083 u88 88) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨(R u65 Z441 65),Z5100,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1538 90),Z6310,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2694 u100 100),(R Z7269 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3661⟩,⟨⟨Z709,Z5486,Z709,Z709⟩,⟨(R u38 Z1930 38),(R Z6544 u40 40),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2968,Z7588,Z2968,Z2968⟩,Z4000⟩,⟨⟨Z941,(R Z5857 u112 112),Z941,Z941⟩,⟨(R u108 Z2174 108),(R (R Z6696 u46 46) u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3186,(R Z7796 u118 118),Z3186,Z3186⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4839 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z6174 u82 82),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2537 113),Z7136,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3491⟩,⟨⟨(R u90 Z504 90),Z5209,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6370 u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u38 Z2767 38),(R (R Z7336 u40 40) u92 92),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3737⟩,⟨⟨(R u15 Z732 15),(R Z5649 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2024,(R Z6575 u40 40),Z2024,Z2024⟩,⟨(R u90 Z3010 90),(R Z7627 u46 46),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R (R Z4078 u32 32) u76 76)⟩,⟨⟨Z975,Z6044,Z975,Z975⟩,⟨(R u108 Z2224 108),(R Z6907 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3233 63),(R (R Z7829 u40 40) u46 46),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4514 u32 32) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23775 ok23775)
