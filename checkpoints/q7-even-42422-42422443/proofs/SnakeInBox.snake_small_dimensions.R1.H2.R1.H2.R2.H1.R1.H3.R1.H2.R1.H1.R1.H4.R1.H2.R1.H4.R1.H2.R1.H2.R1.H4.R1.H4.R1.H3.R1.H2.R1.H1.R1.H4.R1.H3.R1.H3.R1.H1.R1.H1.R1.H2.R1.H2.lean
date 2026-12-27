import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 6509830161) (lf 116558433779736) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 1004400582565707784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 9003056017858387312648) (lf 7449960527) (lf 7449960527))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 1080963973643681836) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319253) (lf 1004411578487455764) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986798679) (lf 1062940778772611108) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570453523) (lf 16107462768) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 8043735274921919152174) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406669852) (lf 1004413778987139114) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056431) (lf 1098989367538090058) (lf 2056431) (lf 2056431))) (node (node (lf 12416393353) (lf 8043564121643404345360) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 15033368672) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1004418179181199434) (lf 7047258149) (lf 7047258149)) (lf 3424567))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 8855419023669752184856) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 990896930509520904) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084186193) (lf 8560054939110678544396) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1155085) (lf 116561319460908) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 1135012667535654956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 122606686879780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 990893079265738788) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46730922074117) (lf 981902379597906006) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543159) (lf 8265096208204882935862) (lf 4362543159) (lf 4362543159)) (node (lf 1135028616763703452) (lf 1044940128856637490) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034785)) (node (node (lf 51129237069845) (lf 131951059927056) (lf 51129237069845) (lf 51129237069845)) (node (lf 680003) (lf 981897976518230094) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 134148203872319) (lf 7449927751) (lf 7449927751)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 89619861700624) (lf 9463472261) (lf 9463472261)) (node (lf 3825524773) (lf 95667980976156) (lf 3825524773) (lf 3825524773)) (node (lf 102158438002440724053245970) (lf 76972189581324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 1044916484390027284) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 1135014320159031342) (lf 5301723143) (lf 5301723143)) (node (lf 7583834157) (lf 1008922871206674476) (lf 7583834157) (lf 7583834157)) (node (lf 1843353) (lf 12818448420) (lf 1843353) (lf 1843353)) (node (lf 2072701) (lf 1099008059235991588) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 684626311150501904) (lf 3691192343) (lf 3691192343)) (node (lf 4362543129) (lf 131954281152576) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391)) (node (node (lf 270363) (lf 8265123208911926280208) (lf 270363) (lf 270363)) (node (lf 56630687883271) (lf 8265123247394833252438) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 1062977070374420584) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 13355786375) (lf 13355786375)) (node (lf 860169) (lf 837765192095219756) (lf 860169) (lf 860169)) (node (lf 51132995624981) (lf 1004423672578670604) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306045013) (lf 8117450179329202356244) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5435957261) (lf 1080969474624847936) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 102266258800686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 860285396503117862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549869) (lf 1044936275599687736) (lf 16980549869) (lf 16980549869))) (node (node (lf 84626873552489231146975240) (lf 9664036880) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550758555) (lf 138552290541646) (lf 12550758555) (lf 12550758555)) (node (lf 1876163) (lf 1004413780866187334) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 1269903) (lf 954846689523761176) (lf 1269903) (lf 1269903)) (node (lf 1613961) (lf 120959097626716) (lf 1613961) (lf 1613961)) (node (lf 68727060930605) (lf 1044909887320260616) (lf 68727060930605) (lf 68727060930605)) (lf 3539291)))) (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 131951596797976) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139655) (lf 882780300131205128) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 9002677717688710758412) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 1080971123422527516) (lf 2885902347) (lf 2885902347)) (node (lf 7315234853) (lf 954865381221548076) (lf 7315234853) (lf 7315234853)) (node (lf 16443416773) (lf 105013293219860) (lf 16443416773) (lf 16443416773)) (node (lf 16577781975) (lf 93463857414180) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 8265105211006091182126) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 1044957720505810986) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 1098993765584617552) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 9297942718657935556624) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 7896161339924160348238) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1044946171204460618) (lf 7852564549) (lf 7852564549)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 368677) (lf 783712100156801052) (lf 368677) (lf 368677)) (node (lf 53331750412305) (lf 1044909887320743944) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 8707691942095406694412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652997285959254020) (lf 123158389325868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 385069) (lf 14630469676) (lf 385069) (lf 385069)) (node (lf 14430036119) (lf 122607492284452) (lf 14430036119) (lf 14430036119)) (node (lf 8255266907) (lf 107757508788260) (lf 8255266907) (lf 8255266907))) (node (node (lf 86321931657363) (lf 1008926174237950042) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 1080963974181027894) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 1099000916571226162) (lf 778331) (lf 778331)) (lf 8657838145)) (node (node (lf 10477894764999764770828) (lf 7896134284241535614992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1728707) (lf 8043744303011894837332) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1044950569250971730) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 13221601413) (lf 13221601413)) (node (lf 319497) (lf 113260167282716) (lf 319497) (lf 319497)) (node (lf 133605361361107) (lf 860285394758287372) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 9002758786880050085908) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 1008906383028650038) (lf 11745239183) (lf 11745239183)) (node (lf 925713) (lf 1008923970718318636) (lf 925713) (lf 925713)) (node (lf 51133398278171) (lf 120952655151140) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 9003001991155533185062) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893331) (lf 8855121781696298680336) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 8855392024062220468288) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564941984) (lf 945863680263340100) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326217)) (node (node (lf 778273) (lf 1080943083460100112) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 1008926171352268890) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 630578717038575624) (lf 8255266891) (lf 8255266891)) (lf 3227987))) (node (node (node (lf 13355901063) (lf 963859940656201752) (lf 13355901063) (lf 13355901063)) (node (lf 58827831894059) (lf 954858784151683116) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 1062972117002059788) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 945837291111841812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 8855301942174068244526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 8117477227315245695044) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598984) (lf 981863889644126224) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 131955623329876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 1564823) (lf 1080947480969183256) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 129755190755423) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 8560036922513145774088) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 8043708241229526974488) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 1004411577682149384) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 828739301008506892) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 107214061027372) (lf 10403029131) (lf 10403029131)) (node (lf 3154468903) (lf 1135009369000722476) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 990873288258060308) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393833) (lf 1098971775351734308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 1008919577168183374) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 9298167915131978907694) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218709) (lf 882803389875388466) (lf 139103322218709) (lf 139103322218709)) (lf 1827007)) (node (node (lf 14698127515) (lf 105562780467216) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 954876378753957966) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 1099000918181838922) (lf 16443580645) (lf 16443580645)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 10469343260) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513262256791076880) (lf 1062972116733624328) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507124990184) (lf 9003074034455920082956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 702640716170477700) (lf 13087211564) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 385041) (lf 16912449580) (lf 385041) (lf 385041)) (node (lf 1761493) (lf 107758515421220) (lf 1761493) (lf 1761493)) (node (lf 16980599003) (lf 1098986069003108388) (lf 16980599003) (lf 16980599003))) (node (node (lf 702645114753925252) (lf 1135026965952036954) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639543) (lf 119859250413626) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (lf 17248952545)) (node (node (lf 10478164982626875768844) (lf 927820696129224720) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1459221259480481796) (lf 8855419056655101018196) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 1098993765584617535) (lf 16577781927) (lf 16577781927)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 927831143100301328) (lf 4764803079) (lf 4764803079)) (node (lf 466981) (lf 123155772080156) (lf 466981) (lf 466981)) (node (lf 8929206034056162730178) (lf 891789698409218060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 801722102901522452) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 12483584058) (lf 13892706439) (lf 13892706439)) (node (lf 7718002739) (lf 1080983764853276716) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825608357357961242) (lf 127558314950692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 9002839863767970807850) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 85771570872336) (lf 12282159251) (lf 12282159251)) (node (lf 12886417560) (lf 8855446067257749012544) (lf 12886417560) (lf 12886417560)) (node (lf 942183) (lf 1044942878508122180) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 778263) (lf 85772107743256) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 1135039055815180400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 6567707497755597504520) (lf 15906726091) (lf 15906726091)) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 1080953530968047640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 95665565057068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308438262509879316) (lf 860278798225293332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 138554908754132) (lf 9003001981259928535060) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 79724123619464) (lf 14362632278) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852154917) (lf 116559910174766) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605909) (lf 1004418176765280294) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 9002956971651933814852) (lf 974943) (lf 974943))) (node (node (lf 101715094462601) (lf 1134986279256424464) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123805) (lf 131955757547606) (lf 16980123805) (lf 16980123805)) (node (lf 1925283) (lf 1044943972181205062) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 8191210140627507527822) (lf 7084369463003828371480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519692063694914) (lf 666607518017028104) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 9002776794681489833992) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 8265096191712208519192) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 105012487913480) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1098955282677268492) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 105564055535660) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 963875879145439276) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1062947375842476068) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46730922074131) (lf 1008922875703066708) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 113261912113206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520916) (lf 1004413779524010034) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658067569)) (node (node (lf 14698111115) (lf 116557896908816) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 963883578008715342) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 122610311200848) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1008892084880769052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 860268902083624972) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 882786895388770324) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771571798148) (lf 13087653934) (lf 85771571798148) (lf 85771571798148)) (node (lf 532525) (lf 1080977167783411756) (lf 532525) (lf 532525)) (node (lf 1761433) (lf 122608834625572) (lf 1761433) (lf 1761433)) (node (lf 16846250203) (lf 990907372917112868) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 123158389522528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705081) (lf 116561118134336) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 1062972119954849848) (lf 70925010313297) (lf 70925010313297)) (lf 3187075)) (node (node (lf 121506572181645) (lf 954842293893496848) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 1008922872817385556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044900) (lf 1062970465587028060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 878287699444989976) (lf 4765048839) (lf 4765048839)) (node (lf 7046897701) (lf 8043735265026314502172) (lf 7046897701) (lf 7046897701)) (node (lf 8929206034056095482002) (lf 122604942393356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 9002812830075578630164) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 44531361898509) (lf 1008908582051905594) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619585683) (lf 1135030259721961516) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139035) (lf 134153237332004) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050869) (lf 9002893911361545863218) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429905047) (lf 783705503087034384) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 117661569302606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 1062972120760156228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 1319055) (lf 819738698689380376) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 107764958093380) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 765686706262540296) (lf 16846250155) (lf 16846250155)) (lf 3359067))) (node (node (node (lf 9731907717) (lf 107212853051420) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 12214255660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 1004403881905946644) (lf 14295916693) (lf 14295916693)) (node (lf 8121147507) (lf 828753594659684388) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 15033172003) (lf 1204243) (lf 1204243)) (node (lf 7852204053) (lf 131953073193006) (lf 7852204053) (lf 7852204053)) (node (lf 53332555767837) (lf 1098983323579875366) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 1098987168514834502) (lf 2105583) (lf 2105583))) (node (node (lf 101715094446217) (lf 95667175669776) (lf 101715094446217) (lf 101715094446217)) (node (lf 16912957596) (lf 131956025983066) (lf 16912957596) (lf 16912957596)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 6509830173) (lf 105563317338136) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 122604673597448) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 8560117987306438590472) (lf 138554573168868) (lf 138554573168868)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 6510092321) (lf 117657945423896) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 860288693024784392) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 666609713080860684) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 954870333855924252) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 100063611633708) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804037) (lf 909832138022010900) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 1098969576328445988) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8265096203806836424750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492372788973043740) (lf 105014769614890) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056415) (lf 8117513259410799607882) (lf 2056415) (lf 2056415))) (node (node (lf 6789122479188201341064) (lf 8264925050528321617936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 138553498501216) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117)) (lf 3506487))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 981868289704280088) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 990866691188293640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194641) (lf 8707628891700623392780) (lf 7584194641) (lf 7584194641))) (node (node (lf 24740957921293) (lf 117660831105068) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 13825065004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 105014769303588) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 1044936275599491108) (lf 2056315) (lf 2056315))) (node (node (lf 5704458261) (lf 1080981571400237142) (lf 5704458261) (lf 5704458261)) (node (lf 466999) (lf 8043744286519220420662) (lf 466999) (lf 466999)) (node (lf 1135030266232471708) (lf 1044957721042681906) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034753)) (node (node (lf 51129237069837) (lf 9664659472) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 8855446074954330406990) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 134155384815696) (lf 6912794663) (lf 6912794663)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 107212047745040) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 7822203199355556839452) (lf 2617548809) (lf 2617548809)) (node (lf 102158438020455122562727954) (lf 122604942032908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 1062930883167944724) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 12215148598) (lf 5301985295) (lf 5301985295)) (node (lf 7583670289) (lf 1080980466318344236) (lf 7583670289) (lf 7583670289)) (node (lf 123159665344664) (lf 14965932068) (lf 123159665344664) (lf 123159665344664)) (node (lf 70926889558109) (lf 8560090982201348735014) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838675991) (lf 6715299469142098378768) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 12885884992) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929471084095471648) (lf 909834883244310596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326211)) (node (node (lf 270359) (lf 8855419019271705673744) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 981902374564741206) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 1099005865245966440) (lf 7315742795) (lf 7315742795)) (lf 3342673))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (node (lf 7046897673) (lf 864786790262095916) (lf 7046897673) (lf 7046897673)) (node (lf 64327135158341) (lf 1044912086343999500) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131093) (lf 9002893894868871446548) (lf 8121131093) (lf 8121131093))) (node (node (lf 44532435656713) (lf 1080971125838446656) (lf 44532435656713) (lf 44532435656713)) (node (lf 1089973376620322978) (lf 105564793733166) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 1004400584578973734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 1062950674377605176) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330320810210796666888) (lf 927820693310373904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845856939) (lf 117661971955796) (lf 16845856939) (lf 16845856939)) (node (lf 1876131) (lf 108864469598278) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 1564827) (lf 963853888912719896) (lf 1564827) (lf 1564827)) (node (lf 15637979273) (lf 127558314950719) (lf 15637979273) (lf 15637979273)) (node (lf 13429734148749317144620) (lf 1062924286098178056) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178845)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 10201530392) (lf 15100813469) (lf 15100813469)) (node (lf 61028331806795) (lf 1004410478170505224) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 747674506507878412) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 107212853674012) (lf 5033385995) (lf 5033385995)) (node (lf 7315234829) (lf 1008908577555300396) (lf 7315234829) (lf 7315234829)) (node (lf 14295802005) (lf 122605479264276) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 990885382684229668) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 954876376337989667) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 9298122879135705120814) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 1062972119015325738) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 9003002015344788996178) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 7822239221555506102288) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 8043735292514105196622) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1044957722653294666) (lf 7852564517) (lf 7852564517)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 1044957718224109576) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 9002839847275296391180) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720907) (lf 131952334995500) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461229) (lf 15033172012) (lf 4362461229) (lf 4362461229)) (node (lf 135804116164807) (lf 105015708942372) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 945863679390810148) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 1008926176385433690) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 8855301948771138011194) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1004410481391730744) (lf 778327) (lf 778327)) (lf 17249050865)) (node (node (lf 10478164982626875818004) (lf 8043708236831480463376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044957723190165586) (lf 16040911047) (lf 16040911047)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 878307490117713936) (lf 13221666949) (lf 13221666949)) (node (lf 860199) (lf 116558702215196) (lf 860199) (lf 860199)) (node (lf 120410819158163) (lf 1004400582834143244) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 8707628896098669903892) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 1080963977066709046) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 1080981565829988396) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 122610311200804) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227619436) (lf 9003074048749571244070) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893319) (lf 684626316250775568) (lf 10268893319) (lf 10268893319)) (node (lf 12886417590) (lf 8043744292016778559552) (lf 12886417590) (lf 12886417590)) (node (lf 843877) (lf 1004418178778546244) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 221207) (lf 9298239956233342550032) (lf 221207) (lf 221207)) (node (lf 14430101703) (lf 1080983765390327898) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 963865983540641836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 1099000914021089292) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 1098959680724140052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 14227767331) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623077) (lf 864786794020339758) (lf 3825623077) (lf 3825623077)) (node (lf 53332555817045) (lf 1004411579695415334) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 9002920942854914785348) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345582600) (lf 1008885487811002384) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953542813) (lf 138552693194836) (lf 12953542813) (lf 12953542813)) (node (lf 1892515) (lf 990900782491205702) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 1826967) (lf 83570937135128) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 860264503768612872) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8265069170114444247064) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 909832137216704520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 76971182948364) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 100066497314860) (lf 11476770955) (lf 11476770955)) (node (lf 7449468971) (lf 12885426220) (lf 7449468971) (lf 7449468971)) (node (lf 134705007206549) (lf 1004423673115541524) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 882803388063301668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 1008919579315667022) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9298239972726016966702) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890928797) (lf 1004410480989077554) (lf 123709890928797) (lf 123709890928797)) (lf 9445859000902036996286)) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 9298113889528636407886) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 115461539381328) (lf 15638241477) (lf 15638241477)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 954848888547016732) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884099088) (lf 1098983321566609416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 747678904554389524) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79174300680324) (lf 138549404860460) (lf 79174300680324) (lf 79174300680324)) (node (lf 925743) (lf 954876376337989676) (lf 925743) (lf 925743)) (node (lf 14430150809) (lf 122608700391460) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 127550328799268) (lf 16980598971) (lf 16980598971))) (node (node (lf 7822122132367603810436) (lf 1080987066810892384) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 123157785346106) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1004423675531460664) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 10537361549) (lf 7896161305839299887120) (lf 10537361549) (lf 10537361549)) (node (lf 11953940565910645915652) (lf 981901275053113428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 1008895936393117712) (lf 2617368583) (lf 2617368583)) (node (lf 303113) (lf 131951865233436) (lf 303113) (lf 303113)) (node (lf 8043744303020015894674) (lf 1004411577950584844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 7748434233061047418900) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 13087752250) (lf 13892968591) (lf 13892968591)) (node (lf 63225610002451) (lf 1135026961187029036) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733439179) (lf 129755190755364) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 9002893906963499352106) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 7822122127965194256400) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1080969471739166784) (lf 1531963) (lf 1531963)) (node (lf 843811) (lf 1044942872669577284) (lf 843811) (lf 843811)) (lf 3277077)) (node (node (lf 86441664369572614215221262) (lf 7600761203478323494936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630405) (lf 122604942254092) (lf 1630405) (lf 1630405)) (node (lf 15906726059) (lf 8559955857719852957704) (lf 15906726059) (lf 15906726059)) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 1080971123154092056) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944579064422562) (lf 1135002771930857516) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832804051) (lf 1004393986301149204) (lf 14832804051) (lf 14832804051)) (node (lf 134706416615636) (lf 9003056024455457079316) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87970662170764) (lf 14362894422) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852154901) (lf 117659421818926) (lf 7852154901) (lf 7852154901)) (node (lf 51133398294557) (lf 1004423674323501094) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 8707854102468317904964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416393367) (lf 6715398548333900709904) (lf 12416393367) (lf 12416393367)) (node (lf 12886425756) (lf 14362280022) (lf 12886425756) (lf 12886425756)) (node (lf 1990851) (lf 1044957722384859206) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 2214830105) (lf 8855256894083166552088) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1004384089891045384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957302051044) (lf 8560090965708674318344) (lf 131957302051044) (lf 131957302051044)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 8043744270026546003992) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 945860934235734024) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 8560036924712169029644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476885643) (lf 1335340) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 1008911876090232876) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 1062972117538930708) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 891813885987192868) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946361877) (lf 1008922877850550356) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197329564) (lf 105015306485810) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067553)) (node (node (lf 14698373275) (lf 117657408552976) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 9298122896727891165262) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 127556167467088) (lf 1892455) (lf 1892455)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1080949679992438812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 666609717040283660) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 81369229459476) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 981891932828155950) (lf 1171471) (lf 1171471)) (node (lf 368657) (lf 113257751363628) (lf 368657) (lf 368657)) (node (lf 1843413) (lf 111063492804644) (lf 1843413) (lf 1843413)) (node (lf 16846250171) (lf 1098999263142838308) (lf 16846250171) (lf 16846250171))) (node (node (lf 954848893111279748) (lf 1135030264486920288) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 466969) (lf 117660629778496) (lf 466969) (lf 466969)) (node (lf 53332555735073) (lf 1098983324787834936) (lf 53332555735073) (lf 53332555735073)) (lf 3195139)) (node (node (lf 14832345237) (lf 9298113855443775946768) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 9298167936022699835476) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1062972122370768988) (lf 16175145191) (lf 16175145191)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 89620398571544) (lf 9597689991) (lf 9597689991)) (node (lf 7046733833) (lf 981870488727535644) (lf 7046733833) (lf 7046733833)) (node (lf 1744981) (lf 945832893937762316) (lf 1744981) (lf 1744981)) (node (lf 8121131123) (lf 828743700665794580) (lf 8121131123) (lf 8121131123))) (node (node (lf 44531361898505) (lf 1135014320964337722) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 131949449314348) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 134148203995172) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 1098976173398556722) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 819734300642869264) (lf 1253401) (lf 1253401)) (node (lf 12550824107) (lf 119860592590926) (lf 12550824107) (lf 12550824107)) (node (lf 1892581) (lf 1098986069003329604) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 1564833) (lf 864774695634173976) (lf 1564833) (lf 1564833)) (node (lf 1630345) (lf 122609103093823) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 801715503818375176) (lf 15772246187) (lf 15772246187)) (lf 3391835))) (node (node (node (lf 10268778629) (lf 878301993364799516) (lf 10268778629) (lf 10268778629)) (node (lf 3020251173) (lf 954863182198259756) (lf 3020251173) (lf 3020251173)) (node (lf 121510330785941) (lf 882786897200971796) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 882796790993436708) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 7852040213) (lf 11677925422) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 1099000915765919782) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 8117513257211776352326) (lf 2105567) (lf 2105567))) (node (node (lf 10268876937) (lf 7600842263873569800208) (lf 10268876937) (lf 10268876937)) (node (lf 16913006748) (lf 14630715482) (lf 16913006748) (lf 16913006748)) (node (lf 7315726437) (lf 111063492853834) (lf 7315726437) (lf 7315726437)) (lf 3424565)) (node (node (lf 2214797329) (lf 8855301930079440338968) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 1004393985495842824) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 1044909887320621064) (lf 1957999) (lf 1957999)) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 119856968712216) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 1004403881100640264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 6272559594774731063308) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 1135007169977434156) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443482325) (lf 909808494965243924) (lf 16443482325) (lf 16443482325)) (node (lf 16577880279) (lf 801734195516096548) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1335416) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 954858786567913518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441811996) (lf 1004418177033715754) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056383) (lf 9002956974950468698186) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 16107110512) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1004423676739420234) (lf 7315693637) (lf 7315693637)) (lf 3522871))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 8855446045267516456984) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1004423672310235144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 9002776796880513089548) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887580933094851559428) (lf 119859854393388) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 14227767340) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 122606955348004) (lf 16577650899) (lf 16577650899)) (node (lf 8389615707) (lf 1062950674377408548) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704491029) (lf 117660831383638) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 8265123229802647207990) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 1062972119552196658) (lf 1826911) (lf 1826911)) (lf 8657969249)) (node (node (lf 51129505521685) (lf 138548129792016) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630403) (lf 1008919574282502222) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 990907373118521426) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 783715955024183312) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 9297942725255005323292) (lf 7046750245) (lf 7046750245)) (node (lf 102158438020456222074355730) (lf 1004393985764278284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 1098959680723779604) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 13087719478) (lf 9731956875) (lf 9731956875)) (node (lf 532497) (lf 116556286296108) (lf 532497) (lf 532497)) (node (lf 51133398278219) (lf 115455096930340) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889492573) (lf 8560118003799113007142) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838659603) (lf 7084234350616960499728) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023577) (lf 138551351017536) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450596896) (lf 1004413780731969604) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178761)) (node (node (lf 270351) (lf 8855446040869469945872) (lf 270351) (lf 270351)) (node (lf 12027664488512300269574) (lf 1008923972329013334) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 1099005860212703327) (lf 7315742763) (lf 7315742763)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 11677319212) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1044957718492545036) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 7748524305053594992660) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957257) (lf 107215269593152) (lf 5435957257) (lf 5435957257)) (node (lf 1089971177395601554) (lf 7822284274044454305838) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 860288695038050342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484317) (lf 8707908139066776682552) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330428900450345598996) (lf 954842291477250064) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856923) (lf 119860995244116) (lf 16845856923) (lf 16845856923)) (node (lf 1925351) (lf 945864786217418822) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 1826971) (lf 981868287690637336) (lf 1826971) (lf 1826971)) (node (lf 1908873) (lf 127556167467103) (lf 1908873) (lf 1908873)) (node (lf 13429788193594314407980) (lf 1098953083654012936) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 138548666662936) (lf 10805780625) (lf 10805780625)) (node (lf 61028331806791) (lf 891817738707189768) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 765688905285795852) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 1135014318951071772) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 1080966172666970156) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416725) (lf 945837291984273428) (lf 16443416725) (lf 16443416725)) (node (lf 16577650871) (lf 1044928579017981988) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 963883583041880142) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9298140893534214635566) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 860288695843356722) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 9003074078436385194076) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 819734305072136208) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 8265096221399022469198) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1062960569982378058) (lf 6778560549) (lf 6778560549)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 837755296490553372) (lf 3691372583) (lf 3691372583)) (node (lf 62128917192721) (lf 1062954524547579912) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 1062926485121794060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321394720901) (lf 131954482479148) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485265) (lf 16107044908) (lf 3154485265) (lf 3154485265)) (node (lf 9076798001593970114710) (lf 122607894986788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 990899676335603748) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657349) (lf 1080983770423492698) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 113262180548666) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (lf 17249050849)) (node (node (lf 10478164982626875817996) (lf 8265069165716397735952) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459221260487139394) (lf 963886876543598676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911015) (lf 1062964968028889170) (lf 16040911015) (lf 16040911015)) (lf 3260743))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (node (lf 3825524745) (lf 117658213859356) (lf 3825524745) (lf 3825524745)) (node (lf 133605361377491) (lf 1004403881369075724) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 117655797940268) (lf 3959873587) (lf 3959873587)) (node (lf 67626072694859) (lf 127556167467044) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619420) (lf 801734197529428010) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282175639) (lf 702640709660016656) (lf 12282175639) (lf 12282175639)) (node (lf 12416630936) (lf 8855401031261475225664) (lf 12416630936) (lf 12416630936)) (node (lf 876645) (lf 990899676537126980) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 221199) (lf 1134986279257047056) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 1080987063925211232) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 8707493781512778776584) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 1122313) (lf 1008895936929988632) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1008901980485435436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 81370236092436) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 8117513229723985657876) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 720655664502898824) (lf 14228414548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204083) (lf 9298023799943902789678) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057755) (lf 1004413778718703654) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 1098986069003206724) (lf 1007735) (lf 1007735))) (node (node (lf 84122774184073) (lf 1080943082922672144) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980123835) (lf 119861129461846) (lf 16980123835) (lf 16980123835)) (node (lf 1990891) (lf 990900776048754758) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 1564815) (lf 1134990677302935576) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 630578720997998600) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 9002758780282980319240) (lf 139104396091621) (lf 139104396091621)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 7896161310237346398232) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 909801897895477256) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1044912086343516172) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 107214597963820) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 927847081589604396) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 1044916484390510612) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 97861903990820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 1080977171206242382) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 102266795671606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 1004411580500721714) (lf 139103322218653) (lf 139103322218653)) (lf 2105473)) (node (node (lf 14698111123) (lf 864770301345923088) (lf 14698111123) (lf 14698111123)) (node (lf 17248559289) (lf 8043744299713359953998) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 122609640030288) (lf 16443613413) (lf 16443613413)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 963856087935975452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 1098953083654496264) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 765693303332306964) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 85771571798154) (lf 138551552344108) (lf 85771571798154) (lf 85771571798154)) (node (lf 4362461201) (lf 963883575726948396) (lf 4362461201) (lf 4362461201)) (node (lf 1843415) (lf 108864469516324) (lf 1843415) (lf 1843415)) (node (lf 16846315739) (lf 129749620490276) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848893111279762) (lf 1080987068958376032) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 532537) (lf 8855446063959214129210) (lf 532537) (lf 532537)) (node (lf 1827023) (lf 1044957721445335096) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 10805813389) (lf 8265096187314162008080) (lf 10805813389) (lf 10805813389)) (node (lf 11953940565910645915652) (lf 9298140914424935563348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 1044956066809110620) (lf 1908841) (lf 1908841)) (lf 3195211))) (node (node (node (lf 4764852231) (lf 1080953530431176720) (lf 4764852231) (lf 4764852231)) (node (lf 860197) (lf 138548935098396) (lf 860197) (lf 860197)) (node (lf 8929188018558074372242) (lf 909804096918732812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 8560090972305744085012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 927848738104918074) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 1080987063388209196) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 129749620613156) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 9003001993354556440618) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159239) (lf 8043483056850111528976) (lf 12282159239) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 9298239982621621616704) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942187) (lf 1044957722250641476) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 1319067) (lf 7822122132363240767512) (lf 1319067) (lf 1319067)) (node (lf 15637995717) (lf 14965792804) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819)) (lf 3490135))) (node (node (node (lf 9731907719) (lf 107212585238552) (lf 9731907719) (lf 9731907719)) (node (lf 1053937981793255562) (lf 837769590141796396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916741) (lf 1004396185324437524) (lf 14295916741) (lf 14295916741)) (node (lf 138554908639444) (lf 9003074038853966594068) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 87970662170760) (lf 14631067738) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825508373) (lf 119858445107246) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605853) (lf 1044957720237375526) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 9003002007648207601732) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 6862972500923845558288) (lf 88520954912905) (lf 88520954912905)) (node (lf 16913006778) (lf 138552827412566) (lf 16913006778) (lf 16913006778)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 2214830097) (lf 819738703118647320) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 105012487553032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554573168874) (lf 9002812823478508863496) (lf 138554573168874) (lf 138554573168874)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 8265105198911463276568) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 945830694914506760) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 8707610877302113878028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 1597484) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 1080969471201902636) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 1099000914557960212) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 909828284765110308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190542357) (lf 1080980471888609364) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976811344028) (lf 1004418177570586674) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067521)) (node (node (lf 8043618171440365453450) (lf 119856431841296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 8265123242996786741326) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 127558314950736) (lf 7047274567) (lf 7047274567)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 123156241842243) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 85769960390684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1004384090159480844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 945837291111481364) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 1008901984982138926) (lf 5301739535) (lf 5301739535)) (node (lf 925741) (lf 963886874261880876) (lf 925741) (lf 925741)) (node (lf 15101239449) (lf 111057050353700) (lf 15101239449) (lf 15101239449)) (node (lf 16846119099) (lf 1062977062656868388) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 131954482544752) (lf 1237015) (lf 1237015)) (node (lf 991289) (lf 119859653066816) (lf 991289) (lf 991289)) (node (lf 12987084341976450695248) (lf 1099000916973879352) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3219847)) (node (node (lf 14832345229) (lf 8265105194513416765456) (lf 14832345229) (lf 14832345229)) (node (lf 56630687948871) (lf 1080980466855444564) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 1099000919389798492) (lf 16175145189) (lf 16175145189)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 107212584615960) (lf 10134560903) (lf 10134560903)) (node (lf 466953) (lf 8855446047466539712540) (lf 466953) (lf 466953)) (node (lf 51132995625029) (lf 1004418175020449804) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 9002839851673342902292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957193) (lf 12886237248) (lf 1140957193) (lf 1140957193)) (node (lf 133602945163411) (lf 1135039055815114796) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 134155384815652) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050861) (lf 9002956961756329164850) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143619751945) (lf 837748699420786704) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824091) (lf 123159127523406) (lf 12550824091) (lf 12550824091)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (lf 3473689)) (node (node (lf 1826977) (lf 10200907800) (lf 1826977) (lf 1826977)) (node (lf 15637995657) (lf 122609640030271) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 828737101985251336) (lf 1941613) (lf 1941613)) (lf 3440987))) (node (node (node (lf 10268844169) (lf 878304192388087836) (lf 10268844169) (lf 10268844169)) (node (lf 3020251149) (lf 963870381587218476) (lf 3020251149) (lf 3020251149)) (node (lf 134704470319301) (lf 1004410478975811604) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 91264834125860) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 15033172035) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460663029780) (lf 138550143057966) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 68725718556701) (lf 1004403883382341674) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 9002956972751445442630) (lf 2105535) (lf 2105535))) (node (node (lf 12416393365) (lf 7822203192758487072784) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 122609103142986) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 4362346521) (lf 864774699392434200) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 1004396184519131144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 8117513223126915891208) (lf 7584211023) (lf 7584211023)) (lf 3260771))))) (node (node (node (node (node (lf 548869) (lf 3195245) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 123155503644696) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 882810539452432392) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 8707529812508821061644) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 1008913529384468508) (lf 2885804043) (lf 2885804043)) (node (lf 3020201997) (lf 12482723884) (lf 3020201997) (lf 3020201997)) (node (lf 14832803989) (lf 1004413777510744084) (lf 14832803989) (lf 14832803989)) (node (lf 16577880247) (lf 828755793682972708) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 1597560) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9298113871936450363438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 1004423674591936554) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 9003002010946742485066) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 783705508053106704) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 138554572243056) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1044946177043005514) (lf 7315693605) (lf 7315693605)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 1080947481506611224) (lf 1466531) (lf 1466531)) (node (lf 62128917192783) (lf 1044940126038065160) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 828739302619283468) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652990688889487364) (lf 123156241842220) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 14362001452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650887) (lf 105015306240036) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 1098979471933243428) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980732527781374738436) (lf 1135024766928781398) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639543) (lf 8855446061760190873654) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1098983324385181746) (lf 794719) (lf 794719)) (lf 8657969217)) (node (node (lf 51129237020685) (lf 7822347307946563190800) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 1080977168320561230) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1004423677276291154) (lf 16577798375) (lf 16577798375)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 466983) (lf 105563585773596) (lf 466983) (lf 466983)) (node (lf 120410953392339) (lf 1004396184787566604) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 8560036929110215540756) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 927848737836482614) (lf 9731956871) (lf 9731956871)) (node (lf 925761) (lf 1135023662652096556) (lf 925761) (lf 925761)) (node (lf 67626206978131) (lf 122609640030244) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 1044926379995037734) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 83572547584016) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 8855365002464456196160) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 122608700489796) (lf 17248821469) (lf 17248821469)) (lf 3211529)) (node (node (lf 516129) (lf 1008885489422041104) (lf 516129) (lf 516129)) (node (lf 12027736546106338197510) (lf 8855446081551400173658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 1099005867393450088) (lf 7449960523) (lf 7449960523)) (lf 3195219))) (node (node (node (lf 11208417415) (lf 927848735823216664) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 927837185984806956) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 1062926485121916940) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 7748542319452104507412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907356971112272592904) (lf 13825761358) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376418857106) (lf 7896071250339426730030) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 9002902928456405270596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428896601853558792) (lf 963849490866208784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 945864779774967878) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 1237135) (lf 1008889885857513496) (lf 1237135) (lf 1237135)) (node (lf 127556637982856) (lf 129757338239039) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788191944845590572) (lf 6789149491433807593480) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 12953329817) (lf 7896134288639582126104) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 891787499385962504) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 801717702841630732) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 95668450738220) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 102262634922028) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 1004418175557320724) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 1062942977795899428) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013756563) (lf 981897981551394894) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 8855446057362144362542) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 1004403883919212594) (lf 139103053766813) (lf 139103053766813)) (lf 1958079)) (node (node (lf 12550643867) (lf 7822257235954015617040) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 8855392031758801862734) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1062972121162809418) (lf 15906709733) (lf 15906709733)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 864776894657429532) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513271053890756686) (lf 1062924286098661384) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 8707908114877520871436) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 702640716170477700) (lf 10939727916) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 532527) (lf 983084) (lf 532527) (lf 532527)) (node (lf 15101255893) (lf 107764957872164) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 1062957271447273508) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525703317) (lf 119859854639194) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 117660227125306) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 1004413779926663224) (lf 1843423) (lf 1843423)) (lf 17249050817)) (node (node (lf 10478164980977407000588) (lf 8855364976076177129488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1459212463387459588) (lf 8265123246295321624660) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781959) (lf 1062972121699680338) (lf 16577781959) (lf 16577781959)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 7046750217) (lf 119857237147676) (lf 7046750217) (lf 7046750217)) (node (lf 120410953375891) (lf 882782499154460684) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 1135014320695902262) (lf 11745222791) (lf 11745222791)) (node (lf 7717969971) (lf 1008926169741606956) (lf 7717969971) (lf 7717969971)) (node (lf 50033349713947) (lf 127550328922148) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025498824900700) (lf 8707691958588081111082) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429659287) (lf 6420169578360718196752) (lf 14429659287) (lf 14429659287)) (node (lf 105565532897432) (lf 8855419045659984740416) (lf 105565532897432) (lf 105565532897432)) (node (lf 876647) (lf 1004423676336767044) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 778267) (lf 702645107706527768) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 9298240000213807661152) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 666607514057605128) (lf 16846266603) (lf 16846266603)) (lf 3359063))) (node (node (node (lf 1677860873) (lf 1008913529116033048) (lf 1677860873) (lf 1677860873)) (node (lf 102816082649227) (lf 1080959575597105196) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 122605478903828) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 9002956945263654748180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 720655664502898824) (lf 14228676692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3422855189) (lf 113261375242286) (lf 3422855189) (lf 3422855189)) (node (lf 53332555816989) (lf 122606687223846) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 8117513256112264724548) (lf 1007711) (lf 1007711))) (node (node (lf 101715094462613) (lf 79172890624016) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980074653) (lf 123159664394326) (lf 16980074653) (lf 16980074653)) (node (lf 1925315) (lf 1004423676470984774) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 1826959) (lf 95667712540696) (lf 1826959) (lf 1826959)) (node (lf 58829979607051) (lf 860268901815189512) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399416036) (lf 8707628889501600137224) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 8043735262827291246616) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1062926485121433612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 107214866432044) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 954868679756480556) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 1044957719029415956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 1044932977064558628) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677893651) (lf 1135020368882270286) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925158) (lf 864791192066850870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053717661) (lf 909832140035276850) (lf 139103053717661) (lf 139103053717661)) (lf 8658067577)) (node (node (lf 12550627467) (lf 113259361976336) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 8265105228598277226574) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 120959097602128) (lf 15906676933) (lf 15906676933)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652258) (lf 981870486713892892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618231379) (lf 1099000913752653832) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525096) (lf 828743699055018004) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 85771370446980) (lf 11678277678) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834159) (lf 1008919572671741996) (lf 7583834159) (lf 7583834159)) (node (lf 15101255833) (lf 108858027065380) (lf 15101255833) (lf 15101255833)) (node (lf 16846315707) (lf 134148203872292) (lf 16846315707) (lf 16846315707))) (node (node (lf 954846693886673028) (lf 123156242038880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 113262583201856) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 1062950674377728056) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 10537312397) (lf 8855391997673941401616) (lf 10537312397) (lf 10537312397)) (node (lf 14295801989) (lf 8855446078252865290324) (lf 14295801989) (lf 14295801989)) (node (lf 8121098345) (lf 1044957723861254236) (lf 8121098345) (lf 8121098345)) (lf 3244363))) (node (node (node (lf 4764917767) (lf 1080971122617221136) (lf 4764917767) (lf 4764917767)) (node (lf 3825508361) (lf 7896134290838605381660) (lf 3825508361) (lf 3825508361)) (node (lf 8929206032956583854226) (lf 1004413776973873164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 8707664924895688933396) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 981891933633462330) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406267060242) (lf 123153356161068) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733373595) (lf 129757338239012) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 9002839868166017318962) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 8855139796094808195088) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 116562057658446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876579) (lf 1062957271447494724) (lf 876579) (lf 876579)) (lf 3375385)) (node (node (lf 1319063) (lf 783709901133545496) (lf 1319063) (lf 1319063)) (node (lf 13356277897) (lf 122606687084582) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 747672307484622856) (lf 16040943787) (lf 16040943787)) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 1135014318682636312) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 864791188308672556) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443416787) (lf 1004400583371014164) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 765703198936973348) (lf 2023543) (lf 2023543))) (node (node (lf 87970662154376) (lf 14631329882) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852204069) (lf 123156980039726) (lf 7852204069) (lf 7852204069)) (node (lf 68725987057749) (lf 1062972118746890278) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 9003074065242245660740) (lf 2105591) (lf 2105591))) (node (node (lf 10805780629) (lf 7084333429808762830864) (lf 10805780629) (lf 10805780629)) (node (lf 138551351525532) (lf 123159932829786) (lf 138551351525532) (lf 138551351525532)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277107)) (node (node (lf 4362346525) (lf 102264782405656) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 74773166325768) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554371817700) (lf 828737103596027912) (lf 138554371817700) (lf 138554371817700)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 8265123213309972791320) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 1004418174752014344) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 6789167508031340363788) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624500363) (lf 116559171977260) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 105561169854508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 105014500835364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 101160438923300) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677893637) (lf 116561319755860) (lf 1677893637) (lf 1677893637)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034801)) (node (node (lf 1286173) (lf 123154966773776) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 8855419053356566134862) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 129757338239056) (lf 7047274535) (lf 7047274535)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 4630814725) (lf 4630814725)) (node (lf 319525) (lf 1134992876326191132) (lf 319525) (lf 319525)) (node (lf 102157552558725185994768402) (lf 105012755988492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 990873288056274964) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723147) (lf 1135002774548742190) (lf 5301723147) (lf 5301723147)) (node (lf 4362444817) (lf 981901273039798316) (lf 4362444817) (lf 4362444817)) (node (lf 1745049) (lf 122609103093796) (lf 1745049) (lf 1745049)) (node (lf 9298289549712696230074) (lf 1099005860212703268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 138551552344184) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 123158187999296) (lf 8120639513) (lf 8120639513)) (node (lf 12986944728738600452128) (lf 891820484734795844) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 8855401004873196158992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 9298239993616737894484) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582820) (lf 1062977062656868447) (lf 131957033582820) (lf 131957033582820)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 878301993096364056) (lf 11208302727) (lf 11208302727)) (node (lf 860217) (lf 819750793317302316) (lf 860217) (lf 860217)) (node (lf 64327672045651) (lf 990868890211549196) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389599349) (lf 7748515297854340235284) (lf 8389599349) (lf 8389599349))) (node (node (lf 44531361882121) (lf 13087801408) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 138546787581996) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 1004396186532397094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 9003056040948131495986) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 864770297587662864) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856947) (lf 13825409102) (lf 16845856947) (lf 16845856947)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 1269911) (lf 927825091356885016) (lf 1269911) (lf 1269911)) (node (lf 1908933) (lf 122610311200831) (lf 1908933) (lf 1908933)) (node (lf 68726792478765) (lf 74772159692808) (lf 68726792478765) (lf 68726792478765)) (lf 3490139))) (node (node (node (lf 684626317392527492) (lf 10940022812) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234859) (lf 1008906378532012076) (lf 7315234859) (lf 7315234859)) (node (lf 117112149942421) (lf 891794096455729172) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1044926379994693668) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460662915092) (lf 7896161322331974303790) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 12839492374438441861204) (lf 882798991828877354) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 9003002008747719229510) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 7895990169053459496976) (lf 12416458905) (lf 12416458905)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 945866978798223434) (lf 7047258181) (lf 7047258181)) (lf 3408183)) (node (node (lf 6509830169) (lf 113259898847256) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 860285394489851912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 8707908112678497615880) (lf 7584210991) (lf 7584210991)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p24131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c4e1d18f129f3f08947cf4f9b87523e6a7eec2131ef13da61d38f689edf194c7b74f5b874e3d6a79ac39b1e693cbe1138f2e9ea70e047a94f63874e3d8a7a4c39d1e913cce0248f329eb314c47ac4e37871a38da58bc50f162d0a861c682a0854f0e3415344258a6a1092138c22504e109d6112827484e7089413944df8a62137a7edc3a3077110161d3840487ff0e9c1ff43fd874e0ff220fc535083d107629a841c884714d4211431787160c5a18dc38b06350c761c5831c88a30ea4228436987120da211dc223047508de1118236847b088c11e4277844a09da170c22705c10b9611382e488b30ea422c44538752114a11ac223046912b629984ac862b0e2c18a431987160c62174c22705d10b8e11382e285cf089c1734279844a09e21e8c3a507a110061d3840088070e9c20144578752115a273c53109cd138e29884e289c314c427044e58a6213922a4c52f0a913ee61d28fb89f230ea47c84f8b844a3e2a7a7c2271e9d3ce61c58f388bcb088c2f24495809612527ecc60b0c693f5e07a8fd580c608e27e9c1651fa31fbc3adc81d0eb50a8e11a823b0b5a0a8a7e7c29f019e032403f476d8eda074a7e6c03d07653f2e7bf83b29f931e0c3eac7f50fa91e0640e87809f8f018c0f84fc580fa3f0e0648fc1841a03d27dfc48702693ef62cb83b89f7717ac2f685768277066409d429d8e260a740f84fb980d616cc1e84fb7819e033401543b387360eca7dac5270e5215027d9c2bb057a264a22ac3a908a91f6e1c680c91c6d1f46390852b1d5610dc3ec87db106620ac3f587d10a82070c24f4fb18e4213e47d281f91f5f1fdc0d587698f321da2755c1890d5610dc2684e3d9c7a3aac71c84611d59151629385449f5b181c30285769f570e2c0a683149f5307e427c85270e42150434b8fa78fde206e40e881a9f4b149c0fc84f90a8121861a3834310c12d3e5a48b4d086e2d3a7d1c5a90b7d3bd67388ef508ca3c2a22ac65308a93e8664e8db308ca357222ac11308a93d463958f511f1e15da472c8e5068221d27cfc3a70bb615da7cec1dd03d6060a7cdc10908ad3e6600b801f00fd3e5e7c78f929f2b14cc29784c29f27017c11d4f918a6214cc2284f8f8b6216b43894e3f8752042422a4e3d9f1e38f422e8e3e9f1f11ac2328eb89ea31cac7a84eed87521152773cee71dd610247764f8d844616a411b4f8b8bb6027c13b4f898e2e197c36642a5871a0a926ffc6130c1e15da1d7c39b075d09b610f808304d91dd61428774872f1cd41cb4dcb81c203946e54b8796f22e1c2768b7e9bd737ac1258dfe8fd300e41dac58507691dd62c285c50736087c041803904da1dd41da47a38fd21e8a7c3c37106a13e162ca86e10cdd3e0e3718f81890a19c27bfc7a50eab1e343aa4f7d8aca159c35f49f58b6627d27bdc12503553de606480f29eef1c741c84f75873616141d84f7381be267a754c6231d513dc61d285350a660f42757c215017103de55585e1170503c607b81d901e1162e757858b0b0e3bda757ceaf0b063ac27b7c11308b10c161c183048e8f00cc1d880710e8e1e727b6c03307613dae1d2806501a60f42766c21f04423b327b4c09507fd3d9e0ed81ed01dd1d8e3f686af90561d8a356c6af0d5a15da7b2c2130173032407a40b5816a004405c4239844608e27b1c095080127d611189f49ec30e1c1cb4f5f8b2216fa7aec3a5042603d403280cb07a1108629a80d308413d6e04a84029eb31ad422484e29eaf163c2e885f29eab1e543f9c7f50fe53d4e355818906ad1aee1c486bb1ea318143894f4f8ca6044c1724f4d8192084c0764f4b898a2db27a4c5a300b20f223a3c8250e8d3d1e30586329e8b1b1c2f34f438ab2201441187f89e83017402d800f1e760d840f84f3f8bce3cf63cf8809902a202279dc1b501d602ba79bc1b303e11dd679b87749e731a340ac83188f671ecc79bc8230f3505d60d380a882db05d40b681f09e6b162401e846f07693cce2b9855f07713cc631586290e253cbe32886bd05cd1d4e40687529e5b050c33e8f2b82d21a7c794c75f0fea207a750c48d026938de30582a49b9b0e0c0a0867f060e1a7c3be8833102d270e4a48957023638dc09a848708f23a8427784fb1386272c09dc6b109c504d609d8013026918de31b8289050e373231bcdc90516378a2f4c093015d04161d381048bcb16a41868067047515362f4854d0bc918c631886f90c6d3c9e2e185e6820b176c04f84008207041408181f0884318542104f1d871a0a8a3a8c2271e39001e00380030ea13c9629a84208f5f1fa43d747a790461eca39cc7390f4d12561d184949e47208c3ba47cb8f521ed23a0c7410f953c860038001100716741e3473d8e7a200a3bbc7410eed1ea639e87a88ea3170c1fa44958b3212541dc429f871a0a7a2fcc17d0261055e408875082a7054c0ab802a8beb17e42ae85f482ab05540a8802a8293052c0a4802a962f1ac40c884e293fb18cc2c7863493eb01ac11d46758f0e20cc41346718cea157c3384323866a0cf41918b1693e327d44fe833f064e27c24fec9f5162e0c944fe49f586720c8419b89f49c470a24143827b1c453c7e760828b1c313b9631286231dc93c76083864905c93c6e2be86950ccd3c6647b843711e53c5e37e86fb1e2b018c03381f09e2701241dc4f11808e04e2787c2030721) (q (ReplayFast.packedGroup 6 0x78c23a848309c542c61c5838d0b6601ac11e50af87160e341fe83ff0aca006411e4f5b8ba23d6a81ad035035542b62ce83c2a157134c7ad50a98b320112853c599091e3c4a852c61f0bc5417632482e29f93020c0544e3f83723c4267cc4a31c7d33962cc8489008b01147ed4ce18dc20dd264fcfc9094131c66388ce107160e1c64f82eb06963392638c38907160b8c82e864918e233e417d8c9ea1470e2c1c690a180be08d284fc3810d4e1ff284ec77d0f1d1946112822305411936328864ca13719fc16683270605426639882150a9119ae334866b1bfd425e7d386a0a12b1d042ac50938cfa050c39081ff02ca1d5c3af87cf103e128434f83bb0b6a0f9a35ec19b0d7a138a7a0c71b1e8101de06280c7005501ce03b80730055414610b90509e2f1be478b82a4a1231a0c0a38306a11f0dac80d508d828619f424f4df98f1220c23fbc7f704c2094c75147f79bf209546ee47858f0a1fda7f3c1f9030e13bc7f38fdea1170ccc0a0867f060d422614582891c29421e14582891c2138a671482871d4938be75e82871c5d03de07b8b7ea10b13b427d8a36a1070564256508183fe05a253ec67d0d3504460a0814314f90436088810d03e141fe0a1907e94bb28e415e8a5ca0ff1c8480ec1ff203941f60078019016d41ee0fe871d066e0e425d3c389031e07c25c8cb91085226e24e3c42716bd26c64d88bcd139210a45d349b1936210b42158ba49363271c21389b0a0f318540698422a0a7051c8295077812641d62e98274a0e709d404b809301e5268e4d18b81085a2e12838c1470d06074c3c18304a0df033c11882a4a0db01040574f4f9e9e0654170506ba0d62e1282bc61520ad419e14f81e706393d3e7a7906705c517662ec8276a0d70b0c55750698356072c0b05007a00e06c2833c65109c53cbe37f8f2f0631419614f826f02a9418e16c8fb6a0c30b347a9505f89ee07fc7a0505d820e0b827a0cfdf1e821b3282dc7850de541661d483a709c1415e06982a4a0ab19247c250538d060c12210c4211f163d427d9cfb30351414639a8548a09f0784792504d8eb61daa825c17d02693f460378fd0a09320bc36644d1830e1342823c1e109c93d460698f50a08b1d3c3d250278416409a821c3e50c6941060248fbca07f010c02e802aa07b0f2c20e503b80ba01fa81cc1e101e93f460fc811d1fa23e9281bc14902aa0d3281ac7670f293fee3968ffaa067062c0c6802aa063064c0f8502f8a8a3f467e8816aa05b1a14389464d8c9a1c4a815c4fb0e36150a814c1850d4e0d62813c7310a9140962e98272a0471ccc31a502190261e4280fc12d025200aa133c26706b13fbe39a820b0a9206f47ee41cd817607347f7501d8a8a3f440b4501b853e0a943078276a03301b407a50178d5e1fb429f501583ce060a809c3911f2e05a2808c6bd09cd403e10680eca01b053418c500b808e02c216fc6b705bd402606380f485bf064c16f8368a00f1d943ad8164905f1da44175005819603d2801c07d1f81400602f82389fff032c211863507ba03d27fec5a904713fee10585150a913fe60c884e49fef07840774ff587b603d27f9c3cb083d3fc608e81aa9fdf0d641328f1c9fdb1e547f5c7f30a893fa60648f1c9fcf1d8c0d64fe581923db27f1c095016d3ece35787589f2f1d7c3ca4f77830e1a9421b84d09edb182c78e4f518c2a3c727a2c7410f413d0640987ec872f0e1c1cb405d80b601740f84f3b8b1e16fa787c20f1ec13aae0e988009b9b182421149c3803201fa472c4fb1fbd218630582a09077044c32982e69073204c3674837995a270a41ac2231ea10a761c6829c906700647a042a384460a8a3e8c67d0fa120ae1118f968e8f0e6c3a345418e4215022c1c5831e8920a61998dcc904b0ae47d948238a523aaa40ec86111c90ee61d383b8902b0dfc7bb43b587360ed2408c39b1ed9200e39986328feb0e7440147df80823cea135c21f04d5150e293854287870e741e143c9873a0f22183c383060d0fd61cf83f486070e0c18142d784420b5a3ccc37f1e1d0e461bf839087630e6c1d843ad87360eb2220c3a108810f161ce83c4878f0e741e3443d874210f2222c3a1088910fe1d0843e882714b4209476f8f321dba3cbc7990f2d1e163cc87848ec31e643b041d38fea074a3b3c7f50ecd1eee3fa87ba8f1b1fd43ef475f8fea1d7a006c78d00191d3e3c6874e8e931e343a4480f9022203a3bdc81d0ef51f4e40e87d2902720ac414478990561e223bcc82b0ef11ff641987fc8e8720cc3a147d990661f623e7c8330f9d1e1e41987868efb20cc3be480d901a204a3f3c80d0fcd1f9640a87e48f8320543e047b7902a1eda3a6c8150e991efe41287be8ff3208c3fc473790461cda3e2c8230f891bce41d86f2906320d4379480190721bca3ffc8370de51ff641886f28ab31ff42ac47fb8ff615623fcc7f90ab11dce40085588ee31ffc2ac41d38ee2074a3b7c77303a51dae3b781d28e871dac0e9400d8e86003239fc73f00191cee39d800c8e6f1cdc0064fe1809612447ed435587020d521abc38106ad0d661c0835889a314a4268449f8a56127a250c52b09410fce1cf83f287ef0e7c1fb43f1873e0fc2221c3a108853f7e29385408a7b149c29e453f8a4e14fa7dec3a31f7904ee298813a9f6b080c7da4397842e0e5a7c9c2231f25) (ReplayFast.packedGroup 6 0x371c6fc8c65008e04c408382f11a4537e66e88cd11b6e14bc6fc8ecd09de0a1c4f34ecd8a620a1c4f24df9850e273a6edc4ef140937461b8835113db27b46e38d971a69285e6db852f142e281c6e1c4ed1419285e2988a0493ab285c50c84ef13a927b669a8db70a5e14c46e18dd119a20bd41758c971a4606dc324810718ca0b9c1ad8d090502279c4f284ed13d937466688dd11a69370e69a8dc319a2374617a8ea1192d370e69a8db70a5e14c43708dc11ba2370c0db8c6519a20a344f389e509d627826e8c37106de34d40f587090cd227c46e1831902560b9a6e1cdc3192d373e29885351ed20ff408283ff199a31942e085651a1200646e08f71050a35cc1ce85851e7e1fa26e1c2f519a1366e299853116da13b45ba4d9785ee33426c9c5310a5e06ec28d4d8782fa359464b4d7b9efe049a6b1cd630e1a1bec31a4d6b892a35526b1c52f0a662dbc6b185330a6a36742138b589acb11bc2328dc71a0636aa6b1c53316e135463558df920c134ee03e80ee9a4f40843664d218212116268dc2ef1895343636f851899c314cc2988ce09a07191c7c84ce18212114a66cc3a91edd314e6298fb91889334e2438cba999b14c429a8cc18ba20ff265dc52f0a621b9428c4cb58e361b3a657c52709ee19742a08ca79f4e1a6a651c1d51fed1dce0428772993f327c17882f31b9d327e6e882fb1bb511062aa84428793110400483c898333d0c60c4c83886a13a46414c898d62137a641c4df18e313145b24c498ba617da61fc5d30be530e63448576986717442004c2d82fe309e0b981f0984314640c88522983706442734c198c3a178a609c35b05cd303604285c307e9301e2ce8051078d1c162ce870484db1714142826c97ff0c2411d4bef8d1a420a5f5c021016d2cbe7a283b2965b134c7cd4b1d8722266e4cd869a963700840594b19808202da58ac1010c82110a577cc49100126be2e885f693371e5c4104999890e412a029c21d010e014c00647cb8dc619c23d7c4c508851e8e01080b08f0708fc04645838b8a160a3b9c4c507ed1c1602887048ee302a427a8f268e171dbc3eb908c8e0b10241e340078812001c3e58f208dfb18d4079862501c226ba046cc7107160e347c6808c8bdf06dc05b44078f5e1dc20f4c5650bed02360f4808d080e16042bf8cae880f35442c68ccc811b07a40468c7086fb15942f742ed8ada17ba174c14314fa0b86794816485ab17447b142958b2a1b7c336408d852a0232169c48d0dc219c2167c56d0cdd0a5616782d3194e0b5414a8caa85ab0e241c382ed19c23362169c389070e0b4c16a82eb19c20a5469d42d5859e349c1c4838719c10b4e16782f105ee343414ac38b070e0d2a046c08d059e0a5466682f11a410a56167838b070e0a5465382ed069632aa14ac2cf07160e3417882d2811b023414a838b071a0b3c65382d3846a017c12d8bfe859f0e241c5838d05c60b842b3801b04790a561c4838b1b864174690408d811a428c6138253199909e604180a6811b023413c82952146301a14ac295214630b214ac295007e0b3c39c82d18f360ec2167d0b107160e3411a82372146013400c8565181a304c20084070fe90a5601f839b05a208842e18295059e1dc2168d0b107160e342cd859d047a017c60642cf8f460ec214ac38907160b441678b1484f302348518bf4811b42c41c4838b071a096c11a8237195e32d4669804d003215942cd803304f2328c0468cbb0802101c3fa87390f362042046c5c5073608841c4838b011a0ec43cd87f90e6e0b541698b1483d331c41c5838d03d2156c11b41e987be31c40f4838b071a0f8414a84bf1fb62fd4007804b047a2fbc2b3867305f630ca14ac1e907c2309c60c870f0dfa0a547ed80491ece2fac31a862501c2268214ac1e918e242c41f08c0d03da1c3c2118475090642cc25884bb183630848578c13052a3d2a15ac0131fb507a663890b10e1e07b41c5838d084607a485790b31fb6003c008823d0aca10020f4cc71216207b4387842307be07a424c806d0e0a0e240f1838b071a0ad47ed800f0022004c016804b009208f47b385650ace166c13c82e91dda30e42738c3f010a0e7c1be80510e1632247668d9b1b2633046818d1b01fa00342c085cb0c821dca1becd631aca037c4cc843713390ad61ef8c7121620e2c23a8483097e42cc25d837d052a35ac6b284c5140a2dec58e8143211619f464f429598e242c40f6870f08460e2c1c38295167a28145bb8b7b16b62c7439181fd211610247f58782852b31c485881ed0e1e108c15a829486fb35ec6c3806d0e1e07b437e81db0c6a03d415bc0e50c4a268215ac40905690a56295838906fa0e2c1c68b5d165a2c645778b5f13fe07fc39081890d561a0c0a3908b0f061e040e982950ffd0ad66cb84c51b2507a60f4806d071a0e1c25f84b91fb62cec57980491ece0ad44cd41e980da31c41c4838b071a07a47ed800f0026012c02483df047a3d9c2b382e9056e30e2385c0df0812265a15bc70f0dfa0e341c3863501ba25e44d082b7132107a663890b103d21c2c23a84ad14060e2c0f48c7121621c2c23a84ad163605041c38b3b03fa0e2459790b316da06241c68af30e1e07b41be842316e62d64641908a9a2f1d043d64c838f06312629680c303a530fe6418cbb05de345a61ccc3918920bbc61f50b38e0a))) (q (ReplayFast.packedGroup 6 0x38a060c0c1007e3342060cdc701820bec66840ff83fe1c847ef80d99f4e1a7a060c0ff192e371c06080d90cbe0eac6db84c51b9e362a07fcdc7018218e406c858907661e84406866701fe325c3608db70a5e14c4243851881ff1314363853f1b1503066e385330a62030206ccdc70a6614c406c80c19b560ea47b78d23035a030206ccdc70b120ecc3cd87c50076056c31c844301fa325c06c80ff1b6d0eae01d815b01ff121c7ca40d98076371c2c483b30f4218e43cd87c5087a110c07e8c9701fe03e400581430fce1e943a7815b17c614941d5806d0086365c0988167033e1d5c28185010d8607fc80e8743036e319406c80a4875716241d9879b0f8a18e422180fd192e03fc005803b087a050c3d087a50e9e2f8c29785250a6214d46cb83ab0cbe2f245d081ff09f6059452d8757036e1d0c63280bd01490eae3f3880d0b120eac27f90930ccd095e0838c12835b11e4670403b93ee00ea06dc0611ee100ee50685dd0e1a1bec29985311b3a18b40d6876b04ae343450680db1aaa00ec6b1843b08720fb461584110f360ed401e817b192d104650680db1aaa16142088d8b0b860e7c29985350f4e0fd42048d731f72018467a8f71043a166c3fc43ed941a036c6aa85850822362c2e1839f0a6614d401988110f361e9c1fa84091ae63ee467a821d009e1cda12bc1ad141a10446c5853507da188c5c741ad81b6355401d8d871aca34d464b817b04ae30aa071c46f08c606b464b40db8aa6036c07189b18a5e14c40de851a81c71c3450685dd0df618b46ce80e31b56358c4d884370aa610446c581ef0a5e077429a8bb5171a2edc204842b1ae634ec4da4bb58e1a28342ee86fb0c5a36740718dab1ac626c421b85530822362c01d81ef03ba2ed42048427085235cc4db8d3b87ae03ba5dac1ef03ba14d45c7842d1a76269a4d8c4111b1614c429a83d31ae636743dcc40916b51dae29a8531171614bc5d7870d0df636743168d6a81b7154c0718dab01b6371c50685dd0822362c38186fb0a6236dc373845f098a1b1c5da455381c636ac06d8dc70822362c50685dd0e061bec29884831b6e1b9c26286c716f9038e23a85310a66114c7c8855f0569036e06d8dab08fa340a06dc5990cae28342ee84111b160e7c01d8d6317c61c3437d852f0a4a14d424480451856125464b8f9d01fa00c418f83d31b3a18b46b9849d093610240288d7b0f721ed43a487a900e20f1c06b80e301b6154c4d8800d0d3a022c40d876a9af736742088d8b07a635cc2048a0d0b860fc460684c518ca429c6db425784ae33420f4c55b03d128364fb85330a622834686cdab07523dbc6708d031ba128366e08a0d197636da506cd0d1b8e10446c584c508be28326b5c427176134366e08d0d1ad636da686c52f0a6234326b5c4111b161314506846108ba35ac64b4a0d8a622d924fbc4bf00751b7e06f84091355161e36f84850b0d202e299853108b611bc2338d551b563ef400984528e971c0c641447f88fe33822f1c28719a1104620885db1b55160e14285828bb714cc298853507fe0ff4010856d08b11046298853508223da46324411882233422c3c52f0a621462208cccd1b820a342c3809f1a12020c2e284110e961d3c791880b04d60acc2f1409f8a6214d404f85db0809104601b8411192e33346e0828d04f227dc61580df1b3927de0bd803a93a71b8c28e47538c920b9a208c4110a7f33346e04411822a104429f8d550ea6274c2418a1693a7371c2ee80a10e061bec0ee81e51b6e06fc37386c714a91d4e2448a168a7f00d407e83a108ca35ec3f444118a5e14c40cf81a71b6e10446e384558dc6147a208c1a71b6e067c2338411034e36dc0cf852f0a62146c6e78752882314bc29886c10a3d09b624e849b0822103c75541ad99c236aa060c2f3192d00ee298803b0a5e0304360851f033e146422d8487090611cc2428c971aaa36ac6e3803d0b1203f47e58126818314bc503803b08aa283428b89d103f214c4502818708b6274c0608dc109d21b8c6e38487090614fc64b8d550fd61fb401e83b50f0e1abc179879b035a348c7a98f2313ee09b41ad8d0888ab358c2998531140a280421b8dab1f22115467086471ba3348c64b82f31b8d285e298853507fe0ff4008855d1fb5030638686fb0a5e18b40608a0713db109c50440c18a6a27fa05fc0bf01821cda4eac81b0d3d274e50686e500751d4e2418d548077285c6688dd1192e36dc01d89d3033e0dbc4ea86e11b820bbc2c38d230c92284c1738dab01f2118409387530f4227b2508cf691b1527b67ca8489076635524eacdd113aa325a4e9cdd1192e274c4eac2fb1b8d274e6e88c970076086c4f6831f1b6e358c5f1852f0a4a14c429a86570dc2370417785871a46284c6d583a101fa11844ea8df91ae612742448d5507661e6c3d28755024e06940d089d3143e284451183bf0e421a8439b881f017e074a4e9cdd1192e0bbc6918a131b5636dc4e98ecc93ab14bc29889d4942714cc2988cd893a736dc4e98dd1192e0bbc69186e11b82161c01d821b1ac614cc29883a71ede36ac07e84370872284c6b98df98a6a14cc7dc8cf507b6090c6154a13874214bc29985310a6a0efc1de84c3091235541d9879b0ff21cdc2e080810809274e297853513a613bc5094dd19ba23a846fc4ecd898a362a6fccdd119a2) (q (ReplayFast.packedGroup 6 0x14bc29985250a6214d41d586951a6605f41f583db1b3235bc20489ff16b22d6c5ae83c7028607fc0b284cf00aa41321f5c3bf00750eae01d83ab077f098461243ab9b0a14d41ed8d991ade10245af41218072122c6a740c1818200dc66540c19b7a33846d38639007615f46c28085024203041d78d4f08c614cc298853516c62d945ab83b308760fac1d5879a875f012c7de412199c2369c01d870d0df614cc2988dbb1b3218b430e8b7916e210dc5b440c18436332a044c5330a6a167c2ce8cf31f7235ba029c03b0112104424a812100a603046a743ab8f4e0e7c1d583f4818300e401d857f1a06369c042839f0a6614c429a80c116c62d945ab88eb076610e421d83eb0f360eae39b87f9009a0efc1d542d18f4e0b42060cd031b4e03042998531155210dc55340c199960a341408dbb010e341a029c121010a340c38185510afe00e42d083af07621e943cf874f018236bc2ca83bd0152331c14080531a090ef6297853109e60ef21d7cd03075e14fc6d745a188ba320a2a8cd030e0614bc2988d4b098a320c5bb84f716fa1b846ac8aa9051a32ca090cd031b0236146a2845d0242363c29fc52f0a622d945b384ed0dc22daa090cd031b0236146a2845d02422a92060c7b70e9a030223ec2871985104668180a103de07740f285311926321c0df8c8f098a104452c845d18fa42a45f98c8b01de037c4aa4411990e324c6818c8f098a1c0c641852f0a620ef627c8b768113028401d81dd03ca116c2468c93190e06fc0448c9b082214fc23e8c7d0afe00e41d983bd0f3514fe64980a103ba07940df8c8f098a14bc2988acf210a1b845694411891a104229cc27d18e910461438c6e881b131458a43bd8dc21f143d3845b06f211dc64784c50ee62c542e58c7706b631d2044c08508b600ec2bd85c3077a323c23e8c7d00720ecc3cd87a50f3e1e9c3a7880907ee0f0404443bd8b8600ec3b987a7100a0ef41e0c28d18dd0ef62e1857b21490ebe01c83b30f361e943cf87a70e9e030640480c08757166c7b88d6e834319240aec10705cd04861468cbe818302142e1877307ee02241468cc6811302143b840878b2a014e3708c48807700ec63285e30756030424280870112014c01d81dd03ca14c40df8a3681130eac24680c0810f0eac0608087091a325a043c03b18ca0eac06081a7090a36da029c4111aaa00ec63280390756116c0608477090a12346d58db7192e13140d38d8b013e33346848dc1050a3f2482283b4807700ec6ce404f8a6214d47b4403b8822355406083ab091a325c01e84851b6e116c1d7879b0f8a1e9c23b8dab01fa013c01d8d8b098a1024221855507e100ee2088d5501820eac2468c97007a12146db845b075e013c3ce87bf0f361f143d2803b0a7e050c23b8dab01fa0e6c5f18525013e342410f8053011215441e083bd0886003426480870ede07fc0fd84308113014c2088d550a623d6c6e08585013e34242e2821f0e1a1bec31683ab018211dc6d5853f091a325c01e84851b6e116c1d7804f09361e843f3879b0076050c07e839b0cae2f8c29785250a6a1cfc3fc863f011204842808b9d03e6068405f876e8243149429885350a721ff440b86971796109c5d040898a6214d4206815c80a710446aa85311eb637042c2809f1a12171410f870d0df618b41d580c108ee36ac29f848d192e00f42428db708b60ebc027849b0f3a1efc3d087e70f361f1407e839b17c6149429a80530e7e1fe431f80890a720484379815d8c362e7a044c52f0a4a14c427f8bc70d8a186c3794053893615442d083bd0886131c37985390c4210ba027c7a50f3600ec29f8143075603042428db708ee36ac29985351ae63ee467a821d00a6131439f8d8b0d02013c3eb84a080a714d42998d731f7233d410e87a10fce1e6c3e287a70f4a00ec29f81430822355406083ab091a325c01e84851b6e11dc6d580fd0736116c5f185250886155431f863d09421f5c3ea804f1b160fc41fb80bf0816022c400876f0a7207cc280404f8a6a14cc7dc8cf5043a00ec29f81430822355406083ab091a325c01e84771b5603f41cd8be30a4a027c68483db00a630ac0ae804f0ede0224006473f8a7e0eac06084851b6e11dc6d584111aaa0e6c29884c50872362c04f8f5b1a1237042e285850ff114fe29885350a7e28422d1c6970aa7206c3ff453f81820eac2428db708ee36ac29985311e9510461d5848901810fb63718518875700ec0ad8f948243103429c86f2823301642d183c6818303046aa812107da36dc08c84751b56367429885351ed2362c26283aa823303046aa812107da36dc08c8dc70e1a1c0c37d852f0a6a36748208dc10dce18b43638bbb1726109c5df43ed890626c21d5c5310a6a0eac5ad4121818235541f080c11aaa04846c58a171856120c6db8c6503de07740f2848b192e06fc0d38d9d01de037c4a84121824203046aa8d9d075710241e98d72824330ac63281ef03ba14d46ce80ef01be265a08cc3a31b8e00ec299853108b60eac64b812108ce04646d58f6f1f22114c4058d230abe3ccc00983d307c2370411083b918ca36746b98c2b1b160e74028808508121cfc3db8c0c8757116c6e381ef03ba11fc6d5845f1b6e26c41e983e118ca36740778d731856037c0718409142e362a071c5330a6214d44d48437135503066e380c108b6) (ReplayFast.packedGroup 6 0x3e442cc855713620f8402940a588b6011422d80db0a6614c41df8f1300a60ad42294053814a307c2338053186d029622d8a1703de077412d8c43197e331c07780a519850efe29f83bf08c2331c12d8c1e8aaf155c6de84671b4d155e23684611b6514fe1d1845b0a6614c47b78d030a7e11b42a8ccdd0a9f0bbc694453f999614ee6de82f11a3d036e06d80578a6614d402b451d8b323c4a06dc0db04b614ea06dc3db01b5133e1ad82a2875706dc80540db84aa32e2044c5b50b36167c2ce85a10a76036c2a780a90112133c29f85c705e2147424783aa899f16d42cd859f0b3a168429d80db0a9e02a42a8851d0aae133c24683aa8aa3036c2a8454f8b3e16742d0853b0b3633ac04482ef05ea14fc2a7851c8b8f0bac044453f8a6614d429f45a184b602222c1c75119c5133e2ce859f0b6a002c05484cf01120bac24d8d148aaf0bdc044455199d6153e02f8bfe8a7f34547dc8ce28a7714cc29a8c111f722fea28ec5330a6a34b47dc8ce6899f14cc29a8c52848b091412d8bfa899715b42af85f6811314cc29a80888993041c0db85f8893b024c13a449b820e06dc78842d385a602a2249c45d18e1123e0be848d1f2911fe01f83b087eb14c429a809508090fae623809f18ad0f26172836887370cdc0d6c1651f2e0e420d0cd8f098a36ba017c4771a05002e0058ccd005e02a61e38c6e805f0fd41e3800b0076027c652802f199602a41f58cb28153171414280830af60e6c01c847f19ba06b4663845d0fd21dd43cd87a50f3e0d4c3e2874f1012068405485e7195213d458a402f813e32941e48cb3007215ec24383b10b8a0a140418039005d11fe1cd84690b063cf43f4443b8cc62efa1fac3c719ad0fae2458a168793124450b4281851a0a0468543c784aa00ea1ddc4871b25058e2048118805f14bc29887a50f3e1d3c0b1400b877600bc6c9800a8777002c243802e82c7202405485e7033e1b0428e4145837614bc298849313a5038e2e982768113167c2ce805799423ee465c402f990e00bc64584091916028401d870d03de1bec0ee85350df9014e2978531091e0fb2017c03b0a6a14cc6408fb918e60f6c1278bf28017014c0058c93190e00bc64e8c930112015c64e8c9318fa11a42988435092e2d9202bc5330a62015a044c5330a62131402bcc8f07523dbc02acc7705e231ba017c03b005e323c2628c8b014207bc0ee85310a6a0f4c1f08c8117e603bc36f402f874602141cf85330a623dbc23a8c771f22114c11085670abe03e400d80451ee22fcc6408c8b005e1024028873b0f52301a005c053014207bc29781dd0a6214d4044800b08fe015424583d307c203bc02b8d951ad2307c20480df134e26b427589aa80af014c044800b00aa015c22f8da3014207bc0ee83d307c235e40778c37014b102406f80e280af014c044800b00aa122c3a540558076364402a86951a5e05f42458f9480ab364423f8d8108be02840f7852f0a66077429a848b09862ee46be817b01de2e42005c08900a600ec0d683eb073615fc01c800b00aa36046c8845d0c720ecc3cd80570ff2086c65f40578a6614d42cf859d19da3ee46b04055807200ec2bf81ad010a015c052805480af00e422e87730f660eca02ac03b0afe06b46d98c1f08d20f6c1d98d690f361e9c0b183f48017022402983eb007200ec2bf81ad0a5e149429885350aaa002c5ee8d811b6611a41d9879b0f4220340a28c1f02f60f6c6b483bb00aa015c6ca840916b62d744ff84cb09da14ec3a18f1b0eae05a21ddc1ad07b635a439c8d810fea058e2048d94828b06b4052c25b198d002e01d85330a6a05140058c17049e33b47dc83e68017014c0a28d9117b602241f58039007615fc22e83b30f4220343cd87c50e72155c2aa854f07361494036817b00161aa426483db1ac2029430081630876126c24e80bf077613b433386931002074c29d8d7c877714bc2928a0717021a5434981670ec21bca0b1c5550a9e0f22052c3db1ac205ec0368bdb0a5e149429a83c3078e127402a8d7d16ba27fc29d904d02c5002e01c857f08ba0ecc3d2874f0f361f1429885350886002c07c8b5b02f6010c29785311afa04c45bb819f085202920a2c08900a60fac01c803b0afe11741d9879b0f4e021426283f3028a337412d8c3707b635e42048da2828b155404483eb08ba00e401d857f07661e6c3e284c5088610f407c8085081a172c3d2874f0b82051429f8551099e096c6008bfd07760d6c0088276899f14c426745518d2a15440be825b1809154634a852f0a622ddc8498a048a7f0214021817b077704c40cf82870151051604483eb08ba00e401d857f07661e6c26287a7010a0fcc0a283db19721024661414581120fac22e8555007200ec2bf83b30f361f14262843d088605143d3808507e61e7439e87a1101a1e943a7854f0a620eec33385b90d86133c29785311792288c27d84270676407403780a4899f12fc5d944a182fa32b21ddc03b0d261a442aa8bd5077510461a6830919410fae0d68d451a96131420883eb196510466a285310a6a0f6c6a087b91a8d0fae01d825b18150eee2e385250b9220043ea84c5087a110c0a284a107760f9a1d5c5330a6a33ec7dc8d78824314cc2988d2081130224060c1ad1b4d022602980c11b0a00ec6de81210916353c2be845b07661e6c39c808917be)))) (q (q (ReplayFast.packedGroup 6 0x1ecc56e48098e2e2b74402c37101691fee10187b88feb082405a47f18e021be43f841038e1e1c340db810302611fc632f866315ba2b0c373851701691cee39d87e983ce03b23b8cf650ee11f5e06586168f933ed47aa85568f731ca47f685568f67144437347af84263d823d1c2c7153d1e667b081b501691dce835896e8ee3401430b476b958e197c5624755836e1e8c098475183e6401a3a6c1bd01691d2e16485b712dd036606c85448e7f048c519473d8592253239dc55d0ab61c3c65180ed07ea032430b46fd8cfe1a7a379c19b09cd1b7e2148ab88d8b0b24163895e8d870b1c54946a99f4e151234ac2c912e11a4e064829e8c4f1fc440786268d23189475a46818192081c07a4667812602ca320c77d0c0118fe02080b28c7b050c80e45f98aba156c2fc4621858a2a7230dc7fd0c03205c34d45f9853208e400c82748bcf14ac83845e383fe40ba175c45d05d5172e38b8cae8b93422471745c78e36417a2e2d0a31055133e15884ce873b07e41ce405388c2014a2dcc57f1f99168601c83b28b3f033c78b459d89e63dda2a0c5270a81166e390882888ff163423f4083850a020a2c3c7331ec1160e23c8cf88af707e481545578e521e622aac0cb1b99154e2988b1681f703ec67a454f83aa0784079453f855e0aa444c44cf85522102264c227044a0dd41bd818f06d1126e7418e3308de39ea135c7f704a2097c6f0408381061714135405b8126016c02f8833203609c209bc04302f604da247c5a50b4e1c4a22ac50d08a90c1633f83048913024c0478f1c88ab111c221c19109c5110603281f0887f081c06381f0887310e417782fb1db510e673582f11ca10ffe1ff8edf05f639521ffc2f105de39ca1fecf8f0476052c7e343f78c9a0b9a1fac535019607c21f7c1fd02c90e762778fde85db21a4435857685d7131420685030fca1f2212cc2cd05f9091630685768443024c13b4175842a03ca093c1f9035503be3908a7c81b70bec1798ca8814b14cc29884ef16d9022e2998a4c80a703f43d740358a6614c43238458801b19243374007806a07bc0ee81e50116049c08a8053000e0034672848901de09541758c4319862fe406f8f83037e254a003c035000e003612a8cb2800f00d4045812700a600bc07d80db009e3394244904102ea0294110857b048a331c65f8cc317f203f4003800c848b096c1778c008443335c12d8c30824f16d4054848f02e9022e12c8263196633945fc403584420964122808b0afe16d4621800b006a014c07e83b30f4a1d54175833b024d0bae2978531033e115417542218b6a05d424780a900a600f42bf83b30f4a1d5412280fd04420d440ad812701163e0c176422181f605d40528f830b6a123c054803d0afe014c1d987a50eaa1e6c12280fd01160fbc1a482550f8a1e9c07d80db073a02240f781dd0a6214d46218ca919960984110864107fa2fe43fc8cbf00be17040798405002201fa1f7cf830b6a123c054834d02b6049c176c25505d7310c0d38cca814b192418482e505c6006c05242d38aa629f2045c08b048b00bc12a8cc6811716d4122808b01520b4c247848d19ae34e4175849b1a49022e122808b04aa335a045c03d01b615fc02983b30f361f143d380fd04aa022c2c38cca811714c47ad8cbf17aa13140458b64856b16547c286e105d909162da8245091e02a401e80db0afe014c1d987a50eaa1e6c3e280fd014203ec1ce80891f060ad4093815b069a0c2412a8ccb195210341108641197e1fe42e083f4856b17742da870d0df618bc01e857f07661e7439e811b0c3e022429785310b720ad41368bb1097e288215aca25097e2eda136c7211fcd091612f817584aa32b207dc5b501f6002c0548c451942011c0ba8cfb05e20bdc67184c919cd05d60f58709091e339c18d82eb0b0503ee07d8ca105ea339c15a824481f703ec679848519f60bec65040fb80a6036c1f78ce9099e15fc1d987a50e9e1e6c3e287a70a7e33c407d8bd70a6214d40458ced013e0ffc6668f6919be020467b8c45050a05d2045c52f0a4a14c429a84c5087e2ddc2218b5b0aaa18fc25f83f7140a2dec04581ff0e4209b21fec4c508821dca1f7c53f19e20fbc2448cfb0c7215f42418cf301b60e7404485310a6a33bc21c8ced013e013c66f8c45043e0ff466685c119ee0a1460c44398a6214d420484c516b50fbe29f8cf101f6014c06d85310a6a153c6728bfb19de00c450b8ced081200345c5857b098a33dc65d8cf2801b01441ce80890a6614c429a840912162e245c58c0708721ec43d4800d07de1fea2a7c53f19e2014c06d839d011214d467d857d0c7233bc50b8ced0812242c1f08bfb0a9e301c2e084068a9f00c406d80510a7e33c431c857d01f6014c1ce80890a6214d44858c0717161ec43d4800d0ff602041f7840519d914fe299853107523dbc671854f1a0614fa2a7c5330a620ea47b78ce308ee14fe1798cfa81f714cc29880fd01f633c466c8ce2899f00fc65043bf80be0c245ff856705c60296184871103de133a029c053014a0efc22d8d0308d611947c18da6877f116c6818d4b08c23e0c6a742b58a5e14cc0c084c2814b029402982b505f6357215ac0a500a60454299853108de3e841d48f6f0a9d029602980a5196611bc66e40a5814a116c6818cc6814b014c2328cb280a7036c052845b0abe) (q (ReplayFast.packedGroup 6 0x1be415e82c912c627cc39e857b072e3d844b5820f0e4a109c4a0811b0bc515ee39e82bd0592258c129823f04aa09442af87850cae16444a183491066256c5d9871f0cfe0db434c8695103e2f1c3f9896b084e15ea4a1c657057a1cf4129825504a2250408d88330e3e05aa3c2c2c9057a095411f89630e7a09444a183491066256c38f867f0f0a25ac5e38b290d312f1e40b877d212212dc4b347858cfe1c7c38086f903f2109c5e3869506da1b9c4ae84e921361e142a14bc78cbe15ec7d3869892870b2415e82550e7a094c12889410236250c419871f02d62ca632f86630d2a1ecc4b249f3857a1b1430a82c912c614b411f86210df217ec1b583710412257434a8f610d4e1c6459489f297672574380870d0df2256c17182cd1d8617146f94b2987020d24419895b144f19fc4fbd05b213527ce15e862106e21a5438c82c904a60954128894113e620cc32f89f702d71a8440f875f02cf05ac0e1816693ef048c25d896493e718841b886950e321b1430a896312d607fc2138833101b197c84b85448fe304947d8476383ea13ec2bd87630fde1fb406e875b0d5e41a2181c1cb035505be25d867080b7188437c8799010602843628621063e0e4c0b78255047e094c3f886570b22203411489f71476016c1a48adb150219fc181869c80b7016c4f989e893ef0e4c2af855b06d606cc4048e471bd20bbc02d8ec306920b8a406c5910cae094c11f8255072605bc18f80a1057a0b24406873d13ee0d24419895b0e3e289a4fbc05b128227ce08d8dd2901b16441c9855b036620245e58de890131c0438686f90e0e26c414e47f184a608fc12a86c50c420e4c0b7831f0142203411489f314762b6c40487f113ee0d245408a278cfe0c0c34c49f780b627a408d8dd493e70e4c0d987730fe22f2c4f9480d84a608fc12a855f057a27dc05a4303903e205c3b3877d06060c1c17781c3101927de3628621072605bc1b8836b03661a54419865f13e6010402d8bc70692392476582e305de188c76d49f39c022ecc6f6416f8e1e1c343aa81b7201605bc066809103e11d8e27d857b0ec606c24a1c73d057a0b244a0883312d6258c08d871f084e178a39ec2bd0e791b164c289f712da0ac45374621904a1b14310896c8d233ee47b5829e864b0c9416189f284bf09fc743408392861a440418a2707ca172412f8b28848f097c1238e7e931b1c8c5f149438d22020c5138c0c864b0c9419f832712850c964c683251295303631b825d1651301e1a389489653421c7524a278d221be46038f610f5e1fd24f9ca27067e0c9c4f94a2796520c945134c0b9dca3b8c30f8ee0980f30040414c05808e26d2600c2bd17752ff615c834713f52fee033823a97630ae415e8b52971f2e3c5d84ba187261c3c3868bc700fe269c02e469197420f9434847d78aba156c7ee87d701e52f8e0fe901297bb0bcc71a4a0d812228325eac9c9057e2d4a0cbc18d032e0de2510c24b1d020a2c705405b80822f1c02d4985857a2612348cba10ac215742ad869117ba0e4c5ea86172002032c079804100fa01d45104bd587261584387870d01923f74020807d069a2f8c0f8830d17aa40da5f1cfdd17bf01044da4bdd8d222e845ebc07d06a12f5604986928d23020c3488b9e97970e4c387870d00822f1c4d3805b02e207c406680b2978f1c0438686f90b8a017c1a4807e977f3ad41458e129743020c5df8ba081b319fc06c4bbf8aba156c5df8617019603d41098a5b857a296a5dfc0c91eca03d4106835097770ae45a04bb780d608e25dacdd7049637824d8c06713612e865d0808297671c0438686f90e0e179414e4bb19d1e09f470b4ba1857a2e7e15d89a08eff1de43bf4899819a22625cec2bb136d2e4e6f18b9184fe37625c7c28b04fe38325c5cc9f1bc926ae39181fd1355265e0fe89968f671c0437c87b296b319fc3318ca70a8910ee32f843a962f19fc2e549a783c2269c14f4b15833606441bc498585760aa44c24ae986ba0b9a567cacf03ce4192567c70f0e1a1c1c0f890630639296e15c82a915d12966091866305fd28de38b865f0d3528861a68a21012a0f6c20f4a218e1e1c1c81b802b063a043c1fa405b8e1e1c34020807f00b63f3a4d4c67f02823aaa4a9c5e503e1020e556869107ca28844d486f91ec2083c3d786910b2616444198a3701063a92190c95315060c8454f49a994421b1441580c913523f044aa4a3792820cfc4194a218d861a441f28a20944b0b244b54a2187261dc45104a2384923a0a510c691144220cc2c985910107188c2bc8ddf1d523adc01982b3049239f4331865f0bf20ecc34a8e890f360dc479180b50106384a510cde31d6a03944b04a11859225924e9c70f0e021c3437c83fd13a608ea506c1b3015d27de15982c912b11d5602387548ee315742ad877093ab427c40b49d3801e26d24d8c30d04751a463488623136126d604881b3016d26c630f8eb28d231a4475e49ad81ba25824d5d08b213a0e424d4c7a3068e3a943118e9e934f0d8404d901a81b31c8406c4997872227543c9480b8e021be440547b983fa1ee24a0c2c91281255616389da92a70c9c19c8a7692171c3c38682e505c60d7408581f091d706ec09a489981260a7a435cfd30a8921a61b682e690670b244b7482b858e0acc531480f8cfe1a6a406c1cb0351202e331865f1586) (ReplayFast.packedGroup 6 0x165c2e38b2915e2320c0369081028612c457946cb8cbe1b2a575c2b905522baa4a0c94113d625ac02d8c7721323e0c4a090990b7a12ec562883791d6048c332883681db127413a809701d9325e12a823f1bd131de02d860b19c6334263ac339067e276a4a6cc97195d250602d8cbb0b2e16f438b860b0ab6250463a84b50976253466f834703fa31cc1578a6b14d2050c33e865d01cd253602d896b0b7a32ec2ee85950ab6182c2cb894118ea12d484c84e90976253438b89db15322a5c63983470cfa197434d881f0ebe31da4a6c7170df21ebc18f865f0d9e20b440d86a104aa253263ac05b0c1631d4671c2af14c9337e15789d699a32abc63acc7500b632ee2de863098eb31d45494caf9d6608fc7634ca781e237b424e82911be1327e8008fd698eb016c4b586f90f5e165c2c785dd0c16156c4a08c74992f09541258e7c99070f9c2588f5c98ef048c0b34c75863e2aac4ee85c703fe2a946398b2902d2050c2588aa698e7098412482531cfd31c613d8dee8f0b197438b878514f92e3e7118b8e8b8f07fc2e5865d0dda171a3dcc3370f71319615f82ad15c5314e2878ff88f0b1e143674c4782363116170869a9863016c30589789857182c4f74c1f89f2036260cc7210a89242e2148aa28c03427c30042e585ca242c010801b01a9305e55584b5154d25de609895992b2257e15c82a912ed25664af82af12b1304e15d8a63858a0ac45314b8b82b20c724b5c05b12d62e2a4b8c97112c12e2e5c58960824f07fc1b6895d030a405c0934b8b80b6182c4b8c2b114c925ae30582bb055225e24a6c24b1d0525068008bb707cd20de73982551c891dc64b582b114d91cee4a682b1145108c64b882b114e5070603e81c080b720e4118820f00b601f43b8405b80b620da118c23100b6282230bc2bd1281016e15e86f910722e2c10987af046215742ad805b06da277403e81c106921cec30b89d304421a4a02dc5f500b52e2e15e82311072016c37c8941041e3d842fa83490b1e16542af836d05c605f45c54c118576272a606ce45050e382239fc11b0e7d08c602d85f5107208c402d8bb38dca41425d0c1410eb6206c0b482610df92cd633f83830bf60dac1b88b35179e0b34353871720b60c1241bcb9f155920361c18d508faf0d347b042318fae1b143eb8615174208c460687d71072082419d8bc703aa056c02d880d0dbe0aec1148393106d20365e3872112ae046c19d858f0bc601b440642318fae016c2ee823097431f5c41c805b0bba1be47b08bb30fae2f1c5d08c0d93922b6a5d0c7d70c2a20e402d858f0b2a157c5d08b9f0dbd2f2e748827d1c311b7e36f896c97431c8418f815b101a01b45d085e30026010c08d843905ce0dac4abca3b0576255a5e3c9c505762b525d9c615046317ec41982bd059208c44b58963884e258a118c2bd059216dc118896a90670af441947d79072084c02d85630ac215742ad870f0e1a2ecc30b80cb0ee21f5c03a807907b6107c04a8f5b005617d405b810d0aa52ece02d88390bea084c1b8855b0ee2062c3eb475d84c2094c3ae4b8b887218941ffc3ff0ebb1d745378ebe887310e475b8e3b05e63a5231ecad7159a1c9431e41a383462e2a594c65f0e2e1d643af8813103e1b2e36586ed0d35272615d89c895732ae4708827b1c3d2ae6143827d1d0d2a361548af894df0bcc17d8e96944f197c56c49f38cc63bd24dac1231287198c34c4839928620e415c8aac92872d0441cc2bd0d8508c60ff823090570d443fb480d901a098412a8dde901b3acc1298dfa9017046c3a14785902620623b1c7250a8914f6392853c8ebb0ffc720474383e63ecc0b246999c9a09ec72246278a1213922fcca5b10562a741578a6e80b7158c02d457b934e07c2081c0470205150e33f83330d3d08c639286270a8907060658fc0836341340b2410f821e07c20d7c8390f21057639080e782d23ca434d40af8cba1a82041c70f0e1a003c00c806300ce02bc1048f3680b7016c0ae808304261f5a041c15d0106039c1448e23050e17e411f8e1c82af02ac0d9815682bb0574114808282bb057455641a3993e37541778df482bb0acc073805b0ab6057453282130ab61dc40c5c6f904261ebc02080b7136a01f404988091f9d058658a84e482bb02ac0d98a6502af084c37c87af0192202484740e78d862ab206cc1af038206c205ec70f0e1a05545d381f12036062c118802a80b7020c02d823f017a0a2471182870bf2387205ec57b04a608fc12886c50c2a18842af86f90e0e25b455c852d017a03641cb8f6115aa075c1078209085227a451d811b0ec6039c56e8a8106da0c640ae8e5a81b315ec4b686c50c2a2ae4129823f04aa094431086991476036456a816106922b6c54081570cfe1a7440b877d212212dc56541618c4225b436286151572036456a89e902362b6c0ab81610dd2059c794869c82c305ac0abc657101503660fa842902ae27a41a48adb01b22a020abc11b15b61c842f140e783ea0e0c0a081610eae1d743ad877d0e86055c3f7830701ce1ba40d185428d331b1430a8ab90a5a094c11f825504a218842fd836b06e22a3456e83810d4e1a644f4834915b62a0438b8a268d3325b40fd869915b6197c38b8f2d159612bc561812302d51a664b681fb0c2a2ae456a84290e36203456d457b84a6094436286150c42))) (q (q (ReplayFast.packedGroup 6 0x197c350c9651fbd1a5684f86a70d07209c36645a58b4a16fa335c5cd0be518f60ff811b02d613e47d281cb1f5d091630882448bc70ccc20945b7802e009405b4545866e06b229ec4490885133633587b2835b07f40d641619036058432b8a7c8827048c3318c4487d30ea41d288a317de22520d6c11b03590c2632b865485cb089c1d486530aed071e45788b10aed071645388a90aed05a644f88a10aed049e3ae81a2815f182c05786211f8a049a0b0c683028e1c0438387d30f020b92093c60b015e188437c8127042a05844f48a9d03fa0d0425d84b50a923abc56d8ac3159601b439181430cfa05a43ab875f0f9e207c24f8a7d086e1974568850915b9058605786c2824f182c0b0812715aa182c2588acb0c1627a40a180af00b6184c2df8a9d0e5227a41a083510fee01b45f14127815e25540b08615058e2a6c54a81ff0e4a109c2588a990ec61fbc40d8a9f068e16dc093416b83fe04747e98fa482c3182c55680af0c2a255416387a315362a5454b83470b6e07fc21387630fde206c331869c815f02bc0b086f90f5e0d2410980c90c261c3c386807d1e9a274c4d38c2682c305ac25d81610c162ab20b0c16b015e1be43d7831f0c2a1c042fd84b10612277c4f589e713c614b421385b70e3e19f434f881f10361fcc3ea87bb0a8a14f40e281c3038e07e42748413093e1ffc4e783e9099a0dc40b089e487ff089411186928613184c02d860b0b7e1be43d7831f0c2a17ec2588309156e2b5c564852d0b6e1c7c33e869f10360ffc79681c703e61ffc52e836b06e22a2c3538ad887ff182c309806d07fe3d3408d815714b90c2637c87af069a184c02d860b0b7e084c18f80c90c2a1c3c386872503fe1a54350863d0a8a178c80e85b70fde04f440d81f10d3a269c1848a6e8d4307fc3928625084e2aec7968ab48d2b184c02d860b0b7e01b41ff8f4d02ae046c518416b82d602bc10980c90c263f747f7818b01e905ae057860b02d627a456a8ac30d2a01b47b246958c16048c37c87af063e184c0b387591fba1abc0508157183e28ea1ffc21301920ffa172c49f20a610d4165865482d7016c37c87af0c16184c2df834d0df2084c3d7831f01921854387870d098605640f889a7061205ac17289eb15762b5c0918725084e178c1ffc06d04a609847a681031c810b9606482130986016c38385b71fba03d408183db07fe12b40d7c6470ce505ae4f08ac1158a2acc0ff87210b6e109c2a287ef10361a7432b876b07fe0dc409a40af8c1602bc0b584c105c905ae37c820f1ec20d2418f860b0c2a1b7c0b584bf035d05ae3b987210d2a25b40b58a808d2b1dcc39082c90e96256c37e86630cfe207c7d487f30e7a14f41b884f70d2905ae1008b58815f02bc25d860b035e02bc1cb831f12b21dcc0b5896d00de198c09181670eb21d7c3bc881f14b2095434ec6a10dd21a720b5c60b035e25643b9861300b616fc1cb884302d61c7c1648397063e183c30a87010e0e12d45088967103e19f40a187d5093e10d421b89690caa3e0c271819989be0664200416b8ee61c7c3a58959063e0d341848663024631cc0b540af815e182c4b182e49087182c307861300b6210416488ab115a37fa420c843108215da4b1c60b12b218540ff86df0ee630643f7881b0e420d1c258896314230b243a58967024f19f434f40af815e0dc430581af0c2a0b9436f89590ee61c841a3812712da3f4451d412786e20b2439e811d09f2049a057c60b12b20b940d781ff0c2a1b7c3b9872118321fbc40d8347015e171c56e40af8d2a1d2c057496392da2b2c037907e8dbf1b7c164896292b3185c4f442e5944a2b52135c26b04ba1fda0d7ca111585016e17281af00b618243058c1315c62562155c2ad05562642571c55b0b7a32ec03e84b90b2e3f041f380c707a120de15f8ae285cb0b9415482e500b606bc15d88371861261e15d82a9130d20de2de855b197601f42cb88368ee301f407842e580b60b942f68cba85cb0b9402d860b0ab606bc37c820f1ec20d2411b877094e706046f64a278cc61daa3b8c55d0b7a13045368771197601f42ca8c7315ae289c65342e580b60b9465d496b89ee2ac24b2c7ef0fda206c409869b0dda3e224a0c2b112c9242e29385fb14d229c452f86630e420e0c33f869b103e205c3f987fd1f4a28a41b5837114c21a9c53942e58b2e163c37c81af041e3d842ad817d05ca01f441bc3e709723d72172c05b0b2a06bc37c820f1ec20d24304860b0abe0b9421c890b12c11b3e36782a905722bb2367ca73055e2a820d7c6cf035e016c65d85ed05522ac23c2c4e703be12b2367c05b0b7a06bc02d860b0c6217b457e41af92820aa402d8c2b00b616f44a082a900b625ac57986cf128218c42ee909909d2182c57584bb106e19740d784b50f0906be38b81fd035e320a3c2cae7068e1e1241bc2b915c920b60a18be28d9f016c2de805b12d62bcc31885dd0df21ebc84c89410c163e0c25a84bb0d9e0aa441b8b048d9f0c7c27482a90e2e197c367882d0ef6206c53e86a115fe095452c476d8f121db2579c05b15e625041548c2a995f003c00c8207016d2bce579894100b60aa43058c7699070d1440a4c7785722b8a579c94100b62bcc154860b15ed2bce57982a912812ca640d88130d952bce37c896b0f5e0c7c02d860b0ab616f465d8afb0bba) (ReplayFast.packedGroup 6 0x1a4c56782211fb902f62ba8573134e065c14c80bd00560b7c1bc4307851209ec725416b82d6072c18343098a1a14f2183c11d1f610ac6057860b05a62e7a0fbc1f710aa0afc47041f785820b0c424413d827a238c15f8856827b0b04161884a8207182c057805b0df204f415883ff1bfe05743d7831f060e0d340fb8102860f0af449e415d857a0ae44714103815e182c18481ff07460ea4064861304260b4c491867d02863d947ee806d0142055c081815d1112195c08d875105b713a424b42d3857a02ba158c05b0c16169416982b10c16188437c822504460a7c0ec87d685a71c1c11882b19bfe0e941d18f9907cd08c61128223044e419a09ec05b0c1614dc05786f90e0e0b6c15883ff0f5e37fc5d883a9074a20741698309098607dc2568231027a0c1a184c2bd10e50c1e33f872103fe104a169c2bd12390ac602d8537015e0ac41698230856302bc305825906620ac216dc05b0a6e0d34169c1f709850ac630580af00b6036412c82b10c2e21c44398dfe85631c8431081ff02822c5c0b581c306e20a4639e895684b320cc4e442318c1608c46ff82bd119908c615e88ca83ef1c1c0ac81f717de0e946ff8223044e0c720fbc60f0c261c1c1d482e51bfe088c18e41c3857a30420b4c1ff0e3613dc7ef87ed10261fbc3bd81230cca32d414482fe81b30af45ce40af81b212fc057413b83ee0e42057c0af09820362057c89b0dfa181c30480d9015e1be41078f61069208dc09d8ad7157629c41078f6106922a0c11680c3070a2b140b48a3d06e22b7c33886651d06094c539416986922a0c562831f03f204940b4836d151e061416685e709722b320b4cac515be19c433281688277036410786f91ec2070c1b88a2706d61bf409d8349063e18242fd8231156e29fc56c8a8b0a5a19fc38b86008463036410786f91ec202bc302836b06e219c45138607069208dc0c0831f0bf61c84485823104b22a14548867f045a190484d425989ee03c465381bd04923b22118ca27046212e414841c381b21bf409d820f0df23d840578607069208dc1a4831f04b228e45148a2b0e4208b433f86630d36205c3be909b060e28b40e1836d0b9628fa12cc349063e198c09282b106da0b4c5368a7f151608b412c877f21350b4e33187211f4a1fc43f781851036203c53a42b1824a198c338816982fa1f3a09dc20f0df23d841a480af0bf62b045348a7b0a4e1c841c2822d0cfe04ec1b8836b158e2a2435389f6827702bc534820f0df23d841a48a7b045a182455980c300b6181c3028169063e28cc0fc8a7b0cfe02bc53483850e42149c38085fb0e0e1b7c563836d1512061440682cd21360d542f38abf0efa3f7c55e881709d2113434d8f4f061103664ee8aaf027612ec06c42918e2e0ac414883810d4e0b4a06cc33f0276036416d86fd00b6181484c85150bee1cea16dc0af05b6298c4b042db8276036437e860500b60dc42fb82db21321cee0de863107ca03c216dc0d906e202bc11880d90e2e0dc4513836b015e17ec15883810d4e0b6c169c52b05a50b6e057813b096a0a4206cc13b097603620d4c11b02cf07cc16d839081b304ec06c8c750e7e059c5178a330e4607f433182e9096a28d20b3c13b01b21d8463a86fd02ce07cc39f909909d214240d48a930e461cea0d4ca97157e1c8c0c390350721059e0f9873f15261c8c1c887930f2a1d6c3b3816502ce072c4d681a88ec303641bd473b83fa06b41c881cb0f2a1d9c7bd4303823a07f427e881505b71e4c3ca875b0ece0c0a158c95d0562298206cc0d9097604ea148c967056229aa0d5c1ab105e3e2206cc13b05b61cfc09a80af0dfa18141b682730c0e085c3b080d90e7628cc64f86630f9d036639f8397063e07cc148909909d21b9431885b5096a0f9407880a101b21d943ad881b02ca1a740a1866315790a463d9866305211d863e59050852339347228a650522392480082531ba90b6e09d82170dfa181c05781350e7e19c451382db193e1f3a238c1410cfe311216dc13b06f2289c338873f0dfa0e5c18f80af0e021c1c1a6873b0f6608c40f9871709fa0ba444f87bb05b6195421a84710f9a1da43b083028f77181c30280af00b621043dd8fac913f0ea41d28bef11451bf637e8aac827704ec44dca93015e338a09dc9dd02762aba3aec71b02361d72447c1e701e91f3e722823f1c9104ee55587cf02761be431ec34d0f5d04ee37c87cf0f5e0c7c37e805b155a18f4258813b0df20dac1b887af063e17ec55887210a4e197c5538a870cfa275453e42d38cfa0b4a421c1e701e504ee51886070c12181439081ff0e021be436f811b0dd213a427788431136223c7d686690dce2aa4224813b1866137a447c3a9074e137c452484390862b4c58a8f588c7b1f3c10980af0df2016c37e8aad0c0e327c3d7863d079b130c16ec6070c0a1c1c0ac831d044e0b945f783a51fea3eb41e683db018a0b7401580ad01e118f65188721063e18f45524843916622d42bb47f7868a41ec32f899a8fd7050433f8aee8f9f02bc4b847bb8562223a3d9c94114d11e0638b87b286ab0b343f787eb0f021e1c84d829106a91ece0fc86de8f4706147bd476b83fe172a3b1c6a709da3d023aec4fb0dd11d2e2e685f0862f088c11383168dfb02bc1598a648dd307cc7ef87ef0fda1d6c35783038606059236fc4fb0d87)) (q (ReplayFast.packedGroup 6 0x197427b8f4081bb389c06e8df68bab20ec5f745cb89fa3fc22bdc71711c914f62858ff88a2b205c51b41138226115a266c4cd132a0cfc4a244cd866e0ce44a544538cbe198c4dd444b83aa1522087c7010e0e1e12085c70f0e1a1c1c18e81f115d21c3c386810b021d11263918390882713bc59e43d1821204ca1e6c5ab07a10b4e16984e686ab390c1798e988663032c20f43138e421c8c5a842e585e2395a169c4e50896148a14cc723132d06b619f8780832f075c3f4417183ae223a0b0c1430359031e5a08b3f084e2cda05ec5d50801020e37c80af017a031c04181610c16184c412820f1ec20d240b88f93032e0a7c066863f015e182c02d866b171d023e048808f03e107de0c08f608333423c05a408380b60584305860f0be602f4063816100b6182c2d280af104a083c37c8f610332184c1a482d3010608ea0ccc0bd018e0584057860b04b202bc30586f9104a083c7b0805b097e05f40b980d90cc6065c5c7874b06e21b8460681250521065e387870d05320a6c2bd418b900a17da0b0c0bd0972031c0578985017a25dc10784c100b61be47b08349063e18244c385fb05520aec423897b108a06644c1897f1f5a14b41c1867f0e4205843f787ff097e062c7d2819706e20dac0fb86a712e90b4e6398deb05122ed2063c2d3018d03b66388de2818f02f40638fc5151a02ba063c0bd00fa070410680af0e1e1c0438687070c16181c302877101da327c07a80c7097e0b94798830984522e4c1248e8104fe39da181c2a918ed0b96318904107ce12e41e842e1813607c2081c67d0d2902f605780bd02060b7615489ee855b075481c4215821204c20b5c6050bed040e05782a905a602f457c810302d504f628990988207040c10a82130c0a02f4057813d213241cc7c182dd06e20ab409a82e1136a290a170caf1015e04744a142dd8206085409e9099017a18143038609015e016c38084bb0bee084c8398b8f037a14842fb8379162a0da45c782e506610ab628890988557075c4214215817a31dc0574167868a059a0d5c3450605040e08180af03560ab44a341ab817a040c4f7416b817a2bea081c0bd015e040c0b5883702d602f44bc416b815e0aac081c0bd0206261c057410382d60dc409e80af017a0db405a810317662e3a0b5c0af055205aa0ccc2bb12e505ae09e80bd015e12ec338818b20a2198c09188eb181a06f405e80af02d6062a0aec6a509ea061c0d5413d82ba04f20b4c65f0e421a820aec2a9015d04f605e8af702ba0dc405e8a41017a0b4c02d86f9042a1ebc18f8af9027a1c84380811b0dd213a42778af103320b740b442b1856238d216ec3a9074e137c45d41998c1218143808af51eb211240cc42b184fe390a10ac0af057625e20b4c8b71f59057605e8af702d21be43d7834d017a0b4c0b4815d15f21be410987af063e016c10a8afd03fe181c30287010cbe29041b588b9116e15dc1848ae10ec62bd210ac72103fe181c10a8b07148a0ac45858c9f05b9085630385c71486327c1e6415d8df205a43d782d3017a08540cf831f017a016c1bc8af703e61c8409e815d0f02230445f8fad02361ba427484ef06aa2c3210ac31f161e1d745894169867e02f40b480af042a1b1417082bb13050b860ff80af00b60b841b581f70e02197c15d8847108a25d47d686a706123d04276898085c3065c057421583e6085458887170cbe046c17484b1161108560f980af0e421b7c0fbc2bb131105a605e80af03160aec4c181691311065e15d894e83170aec4be416b8ce204d405e80af0cc6145434c90771819057658387210dbd04f6390816a8207175c13940bd815e182c05e810305a60ae44fd410380b6182c08181970a7a08541ff80c9017a184c057870f0e021c3437c8707097612d47578ffb01e615240ae8079016e14246ff80210122226422981f11f260c4c37186548207065c16980bd0206182c0578bd5027a0b820b3c11d09e6059a09ec0af0c1607dc09e805b031602bc3058413057e07f439189b7096a0ac44df44138c162d02170cb51057e27120cbc0af017a0b4c0cb82e10572182c30786150e0217ec5a98b550e2e2d1c2968215019212ec5a484b501e62ff432e8b4d1ec619f453e881f102e1f5484f908d165610d43798b4e85c3065c30582d3017a02bc5ea833f05c20afc4e581fd19061e4c40d8413097626da209c7230cba29f425a89be85c3065c25d860b05a602f45aa80af17aa065c5a482e1096a2d32170c99303f61c5c158c1430cfa0cfc209419785a602f4081860b179a2f3c5a88717068a07f41c887930f22204c07b881b0e2e1b2a0c5c66b0999055e170869e817b182c05e82d3141102f605e82d3032d02f608182d3031602f47f782b0817b1be41048f6106e2182c3098615015e016c49a8933174637fc29685cb164e16945e381571e9a08a403a80790179172e37c82091ec20c7c0a08b348317184c158818b0a7b040c30582d316fd14de14482871c0d145609a86711c8a0a2473a435588921af20c5c18b1d5d0cc67b184e68207040c169860b177602ba16fd0871c5102f606485750ae6182c3078613015e016c3a580bd10121a4c5678221144217220cbc60b1709040e15881030c26065c1b882df0317062c7ee42df9eca0ac20cbc6f90f5e084c06485750ae6183c3098f6500ea01e41a680bd1012) (ReplayFast.packedGroup 6 0x14b4293861d085d02762bc81090f361ce441b809c821311fc1d6846919910276084809d196d04262bc84ff021202743e582151989042621a85790abe14b42938177094620443ce87bf0862035c08483b500263bb2084cc4105f6042223dc52b08f513fe2bc852d0a4e00e41d8879d0f7e0384218447b876a2d8a0bbc4a3076a05da228c4bb178110f6296852b0a4e12ec5cb43b58a56149c25d8b6e82ef128c29583db16c611a461140f9809a0f542af857901f205dc01c83f507621e6c39c87a7106e01846628cb7197a134c251847308a105de1ea857902ee118c10ac3d70e821e841d6417787aa013407c8c410abe15742bc852d0a5233148558cbd08e605dc65b88370f561ce43db879b07e6000c1d841778a56160c2518c6d08de2d8a0a5c3db183904de41b8f35075a118c08440f9809a027631286bc80c314b4294880c809b0f542af804d00c2163c07c879b013a1e9c09b8c2f17ee170c01f83b5182a3074269821505f62fc209bc79d0f7e14b429388328213316c61d858318a103e62bc8811185e2fdc01f8f74813b1e843f3809d185e308c2348108813b1e6c39c855f0af214b4295803307ea0274234846f1b4a32442c188091ad902762bc809c80c315e461480611b6a11a404ec0e5029501862bc803307ea36a42af8099042a3254237847300c1026629685290a4e134c6c488110f361e743d387bf0b860fcc218842f1b7e021406b861918c602d428785f4809b01341ea40618a5214ac2938ba9096a2eba026c0990abe15e4296852b01f201340308137075a1e6c3d087390f4e1f143f383c50b860f5c0848d671abe35b40bb809c842b11ec7cd413781f2018402680990a5a14ac234846f08c608543cd8739078a32dc09b8d66842b11fc7ba8cc918da331401c817b07a2310207cc0f9013a010c0bd807e82ef11ec596409d813214b4293809d18da3cd43ce87bf02db188c21741098a52149c27f409d8132188c35e409981f215e40bb803f07ea11fc3cd87a70e7208542c78dad087a026417d8c9881332fa42b185610a5a14a42928043021200ac04083f31b1a027404c816d00fd10f6296852b009a01841e28d74842b05dc23f879b0e7214b429582fb192a08540268061078a35c210ac579007e0fd46d4810900862f9423f87a10fce1e6c3d385630ac214b429485250a4e10f40158db501020fcc6c4809d013211a4280816d033e085221ec5630ac2157c2968529008611ec0848f9b0056134c04083f31b110fd623183f482ef05dc66740f981ae157c296852b0a4e10f4237846301f2201c21887bd0f7e1ce43ce8f7500020f1465b8c6d0b06331207cc0d70af214b429380f9100a0ec221ec0d70af2052a1fac3b31e8a0f5e294852b0c7210f207cc03f01f205de2c78cd4829714b429384310c8a0eb207cc03f199d02c631c8bd90ac61584294852b088a10f407c80fd08b631ec02381b9005602c4099814b02ee0fd21dac5290a56118c31c83d7076904de17d8c7f08f2042409b44ff8d8e13fa417c46908de35b463f879f82f60f421ebcf4508790f561eb83d48b8714b429485c307e10f561ea882f1b890f5e1ea8dc50f7a1ce441b8d770f3e0f4c6ad43d587ae30d4296852707aa1eac3e0883381ca10c21eac3d7186a1e7c6ad852d0a560f521ebc79f1ab60f5c1f18dc487af20cc3de87390f3e356c41b83d71aed20de296852b215920ce41783e51b8920be293852d105d203604283f287ab0f54406482f8c4a10ba407c345188920366bb880980a20f12403c52d0a4e11fc402c64508611e7e66d852d0a4e11fc35e879d0f7e0b2421846bd8a5a149c3cf41758e623f940ba8f4713fa3abc24486bd18911ffe02d89fc8fd32f2c143827b1c49004e0098b1a847b3c5411e47e58ade15842fb45d98fca0bec1788e4e86c70d8c2ec47e59c720bcc74947b38c1638dc3d982a08fa3193417147cf92a638da3ddc2a11e3a033c11d464f8032033411d8e36880304143dd84008c97193c32587128f9b1a14389864f09591f2e23484631d711eee0668f1c8f67033413b479f88fe191421747858b9e17da3c0ce6305de3b623bfc5a9047519d638b86a7205219d436646458f821e7a321c6450c861c4a3b4c06f097e28723b3c7310c691d9670182f31c1d1a565ee8e848b5f182439582071ffd140e3998609019627f431989af1e49063634a850282eb03240ba412d8b5e1c4a094c12d02520e347db81f1031a407a3b1c65100563edc02f82a48ec308fc1288ec4854f088c153475185de397239fc4f1086e3c2a39ec14d03051cee323845086fb156c1be471b89e2197477a470f8e3a349c83d46fd89d21502003c00700751bce392871b16a91ba627587d087a306e41e845858bba1612189c71f0625189e35886268dbf1ac462946cb8b662eda35ec0411ff602da1a1c3430d522d0a1a1c343068e27e2354c34114151a86491892d086e2472320c05f0c811a7e3808707095a077c27146958fca1e7a2a6c7bf100e15322d6c5ad046d19566398c971769194e0648c9e8c8316b411c43d1808e11ec1e8458b80262faa048c091016d044e32981128b0b16142c54617977e0a247168287177d183e2778b648c0f0ccc2384605802a008c05b42d39cda118c7304195832a0b4a300c9c7170900362ca800c81df1c8435480ee86af0c140e583568bcf))))) (q (q (q (ReplayFast.packedGroup 6 0x26296852716ba14a45bb83fb11f6001400083a7009a0f5429284a3089e1374223844d16ce09140048469084632445f08c5f03b2032c7b9903f184501be296852716ba14a45bb88fb00de128c2278447089a2d9c04a800908d2011c648406f8a4e00e62588b6708c611a46d2403387aa0e9c00080050a5a149c5ae852916ee0fe46a680331aae1b1c5c186b10dce1cac3118b7e80672f64296852716ba14a45bb88fb009a149405840058a56149c5b7800120a2000c1ea852b09822cec23d8b7314060d14002846d00120f7c6da400988de11b46a640058de207240e886eb02ad000601c800307aa14ac293814b09a605dc00280010aaa01bc0198507097e26f45e28a1d0ed20022019c52b0a4e2eac4d98bad098200cc50a406f8a56149c0378663178901be22d8509026d00ce0378009868e037a002c52d0a56149c5cb843d0a122e245cc865d173500061ea804d0006052c269810907ca0f7c0bb852d0a5600046a48c1d1ace00cc02883c50e721e6c7ba8f571b5900061ea80030296134c0bb804d02120f941ef84d5007214a4292852b0c7205b400087b10f5a1d243a083d7088a116c231800500122f6460480e500e2056c2df848f0a8e130a0b6cd3f02da303a000c52d0a560f0c1e2854b000201441fa8c08821305dc296852b1ae236a408483e11aa6162423183f507ae00040bd41099b5205dc6b8852d0a560f9c614810900a20f5c0bdcd17078905de1e983db07b230a46a98da902db00cc2c483f4829700e41ea85290a5600b60168663178504de295810196c619945ba403987aa00e42948527096212d45d780f98cc62f2206fc6f1039207443758f2a81a31c1c20a84ac80c30c7c022c3331e722c9201cc4b5096201841ea804d000600e402284d3013a11bc2318c8d1b52037c62d83a70a4e23ec068810107960f9407c41018a4e3dcc1f28c1c81bf06e425c8fbe813b149c5b34045896a0f5402280df07aa013400184d3013a042401c83a7020104267f083df1b52119c64a41018796000c02683d50a5a14a42958d531a9234fc1f28639181201441e287ad0e8211140808d11044e034425681e70b4a108a07cc1970959037e04e8039000601341ea84b9008a116c26b84d509a60e9c375852b0a4e0f2c5f790791b9a079c25686850d123e7c2bb80150432089c49b883d10da22f446483b906d2198432c882919fe34fc46c822f1e9209a4203409d89a612d4258809c81a3169c3428576813b14b42938b8d00060f540e481d10dd62ee425c83cb14322fbc59085430666207c40b875f0efa05941798304807300e41fc806187aa0116296852716ba12bc2848b5716c219745af4039896a14a42938b768007018402283d5000600e41ed8261181101861e9804587aa000c01c861d0a5a149c02280611a7d0116001861d009a14b4293809d008a10bc3de8739106e303c12d8cb6813b000c30e83d50a5a149c22d8475013a1ef42174061906e1eac3e0842e807318742be817708061ef43df87390f3a20dc79a83ad1eea20442348463007213fc23f83ad08c62044030814b09460424294852b09a62db2030c4631ace20bc607402d8a5214ac29384511751000e001806100590256122841d08460254068802a813b1ce43e2883707ae359a030c3d500c2116c82083af01be027461d40df80c2116c1e9804d008a14b429380f917ee32dc06f883708621f043d540f980c2116c1d7804d008a03e417d83d481f32fc412d8c6c80c30134295852700c23f6c25d84b116dd027617d8c4080c30edc07c402d80060ed466a400387aa15f4294852b013a000c09b8039005a0fd41d88d8d1b5a1e6c03087391b7220dc2698d7509462db209bc09d00060f542be813708c60fd41eb80330f8e30bc3d4883707b635d209bcc671b5a01846dc847301f211bc64c83d102fa05ec69b8263185d03e629380f908f501862be84e908d208541d6402d80720b440304003809a0f54296852b0a4e095c0b68003086210bc06b86190be619ac2e0856d0ba204dc05a802d0146292481e8a4c826f14a42938ffb0dbe2dda016c57d0a5a14a462a83f10f6a1e9c3d4879b026d000e2be852d0a521ef43df87390f4e1e7441b83b110223cd41d6802d000600e4234846307e610d42f9847f09fe3f8c04a8f630b5e02ca27fcc5107b62fb223fcc551b0635fc60a879f190910d62b685d11afe357c2c18c8482db0f542be804d0a5a14a429385f70bea17042b685d10c3210bc3de87bf0e721e9c3ce883707e23cd41d68d5f190a118c2c18d7e816317cc2fb86090e561ac4389868518710136026816d0161100e29685270b8610bc3df87b4876b0f8412d8c2e82db165c296852704aa335430e842f0f7a1ce441b83d3196d02c602685930b2e36fc31885270c4614ac5b884b516fd0136026816d0161095e2958527182d05b6658858f04aa354a058c3b5009a0f5429685271aae095c05887bd02d902c62ae87a70f8a170c6a1809521563d8c2018d4909ae02c212bc04d189e01346ab83d50abe14b429380e108621f0c3a78cb1051a00dc17d827905e231ec67f82571a210ed602683d5076a354c2c78d5719623534363852d0a4e188c144854d085d0ed6026809c81f312d45b3409d84aa32c2026c3d5009a03e404e42158f361e7439c87bf106e05dc6dc8dad1aea11a4251847a82ef) (q (ReplayFast.packedGroup 6 0xce435440b18ae2158c2fb40a78bb21e02043c5650aba16fa042c56b0ac616fa027c225054d00de66583c7006e0f7c6a74037806e094c6124037878e0f746b7858d007e366404280d7006e361420483b10f3a094411f87bf1a6633cc219805f0b5218645ff8f5f0a7500de0278036810b14d401b8531010a3da46c240859b320f746b780370082163401f840907621e6c39c811919e6017c2d4807f04a234cc0bc8bff01f2324a01bcc61006e021c1298c251b3203046a7858d01620ecc3d2874f01c2029c13c80851a0e027c6c240c184a630941f183c68163116c0588dbd1a06369c23283e5001502c623784630182324a043c0b101ce021c06f40f985de347a06fc0df01cf09ec68340df9b7a0bec649828718c2024c068c0470bdd02c61448dba813b1c7419c88150f262ca43c84095812a39642318e52812b11bc2328edc80c30c9c166867f0d4e018428a406f8e6618ba030c77d0f0e0d5a026c4fb03f23d02022c4f11045002627984d080070e343098712800314b400080030a52002429584b51729000600484bb001200040228ffb0ce10116026800920a2000c00086570de214b40e481d10dd601143968549042229244ff8b57166e01845af40458012000c00086570dde14b40e781c90dd614ac022404d8012000c00086570dde14b40e781c90dd614ac283850b0a12011625a84c11736295c5c48099141d00b637085f68013000c296852716b9000e0008009013a000c03786f50de207240e886eb0a56149c5b780450ce6002437c852b0a4e02745b7802d0946000c20e83f900022e0447f806f0de207240e886eb0ab6037a016c527013a1bac0e881c90de2000400486f70dea1be4001852b16de011425c802c808b195c2598455012900b601684c28007002400187350162013425a814a8007002402680b10a52149c2958bc1063e1be437b83cb096212e40018a1f02260112058c04d00121be400086570de214a40e481d10dd614ac293809d17820f2c25c8423143e032c07380e513810276004872d02de0002026c04d0a5214ac5e1406f80121be437b80010cae1924323806f013a1cd401686f70de214a40e486eb0a562d2c5e18b1d0a5614a45a5831f026e0cb48068b22813b149c037852900121bdc37c80010c8e14ac0168bc080df027400486f50df20004323806f09c60784211852b0a4e0f2c5b7409d80121bd4000864700de110c04e872d0ce10276295809d0e6a12bc25e810114990276295852716de000432b86f1039207443758527096602565288a0717020cfc623406f8012000436b8f80805b0f2c001c003084500260588009000200b4242809c805b14a4058852700de00b400484b1175d01be01680d100de128c04a40d1805a03440f08419021e1bfc25284e281a300b406887010796108a068c0b10012149c5b3802d0a4a111c27181df03c6034438984a7084502c625a802d88f60026004802d01623fec07c80b100021b8c084414b898204da084c009005a15241088108826f14a42958b4b068a286a084d05102030744375852b1676151450140f98a562932058c45b0ce20002016c0b100130024016804d896a14a42938bc8805b149c37581d1039214a43788001001212d41e5804d0972116c00086f10a5207240e886eb0a4e287c01681af17dd013632b85990b220f9c25c806d0212287a004c4b5009a040408784a5020201340878009083a0fe41d386890d1a1bfc0f685250002190c06581e108b6149c2718295097203e447d857681f3000432b86f10392074437585270b32164431683e7134601b458f80f9140d002637f84ab0011043e0f681e70a4a1c4c1e584ad09b61072080c707009a079c20d84ad0002191c1d480cb096a1824306861100021bc40e481d10dd6149c4d180df8972195c47d810f140d013600086570de21bbc0e481d10dd6149c06f804d096a12e41e5841f08460e9c1fc88fb140e2e040808647021f15dc2cc859107ce01b4084c33f01cd04065f7869f163e13a419984710d36047440c8a511026154c3668b8281f30ccc073409989fa41242e54061823a203a026cff30132116c00086570de214a40e481d10dd6149c1d384b509720f2c02689291792287c2118113048a16642c883e700da018407340df8c220f3c211409980021bc429481c903a21bac2938647009b12d425c83cb143e2f245f7802d8bc62c92004c1e1082e139a000c3d50a52149c0168009000203e2019c41d083e1c1c001c1e709590006000800307aa00cc0268177083a107c38081e109cd013601980010132107401983a9005a013429380b1089a23ec12240998012000c1ea83d907a60f6c6a98c290b1211a404c8db4816314ac2938b6e812b107420f8701208d01be26f84e10e02413a01cc19b202100ce01683d50012149c2968663174900260168001009a11ec29685290a4e12c45c68919175e246c1e58009021e1134122402d896a0f54294852b005a12ec25a800107aa14ac080872d0a12112c3134009883a3c9425183cf03c2139c002c6b50d7215da000c005096a0014000800307aa149c0048db50066354c23480948067000400180091b6a01341ea8527006636a423a8b671fb611b40258c948067149c0008003001236d400283d508be0252004c3df009a0e9c002852700020f54019806f001200e204ac4b116cd) (ReplayFast.packedGroup 6 0x75427484d90e2617ec081c009120e027448488ef11e61c5c32e852b020507560ea85490353002404e81a90d46086a0fcc907013a07e210dc09d0012241c0fcc8ff11de07e42f38908801300241d48553110200241ee84e90806241c10888ff0e4207e47d287ed0d5e1e8a108c09d11dd059e25a88f2801323dc10d872d1ff60024828854901c208444838723013a00a400f8025002e23bc440816701bd002610d872d0012240c37280830c65002604e88ef04363fec440821b11ee241c16383d70e3e13a40c486ab0a520e04014801f004a005c1d283a70752101c45c82bf0f1a208c00488f308322fbc01980df118a23a40f987ea857f1c7c1d283a9080e2004149c67d0cfe0fc4479421b91ee241c04e8573005215841d18017075223fc13a821b01c223bc1b8851b0ce604e44f9421b813a09d448383a5075223bc37488f317de086c462427589d623ba10dc32d0f91071e33f88c4838b0f9407a41a9874e0ea42738c2109bd05961d283a70752399c73484091cc9027604e890682c30c7c7b0415d83fe21aa04ec4b111e612fc04e414184060ce407740cb874a0e9c065413f8e420e7209ec345131904ee39787ae813b10340a1833f0cfa027409d80e10e4605840fe8723067e0e8c1d4839107361e4c3ca811510361fcc34d8657092e13a428b85111f6a221a09dc09d06e2050c19f867d013a00a400b8131027a04fc0a081f30275050633e833f0286005c0148131027e0e8c1d481650eb21de40a084970cae227411482fe8283144447f413f87460ea439081ff188a059432b875b092e1fbc37e413d8236220204ec09d116a027449f84bf10ee0cfc0a085730ac219bc1d183a9027e0384391813d03fa22341c8839b0f2a04543f9849709d2144c7da893a827f0e3c1eb809d0552230209dc4bb110d027625f815d01c2071438e881d0ac215cc337809d10ea41ec3c987950eb61fcc09e888b027610f449c892f09da3ed209ec0290746005c1d4819f035204c416d413b88b60e8c1d4841b092e12bc08a892502860fba04ec71d013a04fc51b88210f2e04ec2ab82bf058221bc09e8872827f15cc2b0856f0ad20e941d4867d0cfe0bb45f7885e813b197c38e839907460ea483d81fd0fee1e4c3c7809d0dda19e433d867f0eb61dec3c385df0b0a1c3c2748497022a0fbc17f82fd039604fc10d82830ab20d643bb82d6838b1c742b985610ade15a442e81c707d21fda0aec4bf0ae6158433780290ade0e8c2b4801707520a4c098849704ea21740e38879035a07cc08d81c502ba141c4524275852600942b7838f07ae09d42b080170bee02dc5c7429385261584104843d097e15cc33783d1004a15bc1c783d704ea15842b98569072e3d8438a87330be22e3c211885d038e22940ff84ed067e1b0a149c561004a15bc1c783d704ea10f42b9866f0ad20c7c1b5842f07a21f945c781c71122229444b87170cbe14a40308189112a227c33e8a7d102e1e1c84f829306b10f461d183a9037a0f4221ec50d032110d62958529124104f642c813d107d10ce398863288630e941d488c717de24321f4c67d0cfe0fa21fdc03911b505061d283a9028605041fd404d809a3d040ff8858884b08ec15240cb81961092217c6a70d4a235a211c5730ac200942b78569038a09d45c7441b923e144c445440d8052007c012801701bd00fe01f858d165e103220cc403096e3c6220bc0390a41101e2ff85fd11720f3447443fb919e2fbc49343cb874a0e9c1e540e18052007c012801701c10f5e1fd83d7080e237a0bac60b02e9105643e888d00c221ea1f1c35b05c10f561ea83e31119101e2db8fdc880714241ee43fb87ae237c012856f06d609dc1fcc0831fd10fd6187823a85c3083c1a4814d05c20c621f9c349029a3cba1f8cbef118905a60ff816887af0f5c42743e3927613bc49843dd874e0ea464443d7857622721eac3d509ea13ec49543d5910e13b444243d387a613f427d891a87a7220c27b888687a306dc24b43cf8a1606421e6c615074a0e9c06984248797182420e4191832241621e2c6a50b3a1c5c32e87d90d0508161028ba687870aec15c89908773083c39983491ec10ede36d86d30e250ed6399816e86cb192c22b4263962a0d947be424794ca0acc556422f845e091c1314269876a08fc13443b59c36095470540a78bb2029a1d8c5cd0b9e1c4a1abc3570bf10eb60a0833321010d5e31083278106072212bc60b04ad0c1614b903101c5096612c877285c31bdc7b042d1932a0ae44b742cfa066081c0f880f301560552082c5cd0ba63fa205ed057017a0412153c55d059d0a561b183950e25041608282a084f31224836427180b61d2a0fbc5d303ed09a61258e1484c708bc73c824b1d45096e31880830bee095e3958634848b2a4c1628960845f09543b04219891202da10ac6f70e0e18d20fbc0e304e6025c15241d189121d8a0e7c6090799072606482a4837316a40cd41af8ba608820cdc14d17f5065e3468b8a814f029c758417b841e1cf20bcc23b1f1a018c78e41778baa3ce20b7c20f03ed05b6299902c82af11742c685a08297281c4f689fe826f02341248bf482330df479d41138e661eba087cc6f01b63372084c5ad1f1a18d2080c0c90d263c740f8861317f503e6138809705c1039e1a8831a81c3237c46e802a81bf2194431802a8183))) (q (ReplayFast.packedGroup 6 0xa1c1448e3081c30d3c4f88ab881bf1c0431a403f88ba00fa012c1930049035e3c1813681a71ccc7a340cb869205ea05ec7290de502ee2678014813b14fc00a409981260d8a042c001051e00547db404f857a2a32026c32f174101161a28298807307cc2bd4033865626aa013c1c115c5008e7a88690803b005415782b311c1005645b8223044a218445b801d07fe0054013802310aa10a448a40278446009a00ac8b707fe005411189330046009e042894c8047005445b801d004e008c4294027802a22dc00e842d08562442011c42710a100760698615009d005645b8227004e00740118223044a00541ff865120ae218414f87070bf61c0405d81e104620da401980390a7a130447388d1109a240446188f501be241429683810d5606240fd871f135100e61118023017900ce45b8223004602f445b86510446089414f81d90df2152445b83ff0ca2088c82b8225053e02ec38382310976078438084e9044e08941b488e710fe234442688c30a5a06140fa8033096a23c2019c227044a0da4468838111da15d40138499028e3bb43b784e70fc2208c47a402987b61552012c2d906d1007e3008b80802f16a47c940098b120eca000c00900022202004c00911a600a404e801f02b6005c0cf8133004a07fc4838721009a0e8c1d283a7075200e4477851b023a13e47368e610986118c5f786071189009602688fe803f0134483809d0052007c012801711de23fc06580df04ea12e447980330cfa026442782010a821fbc3e98001093e22040e5804481330264000c00911a60dbc0004099803e005c014802501be01f406b8907097223cc33e8033013a013447f80cb04ea1c841d483a70012234c01c83a3074a220428d813f1df63bbc6fe87ef00a21d1c40d85890afe1a5a026c4b500023fec019804d11d21304440809d11de00a400f8025002e037c099811d02c9013600080cb1ff622040c3803311e6100c21a89070052007c0128017074a0e9c1e68331083e22e442780bb070a07d426080df02861c2a019c09d009a23ba000c9090002084427880ca800303842b98561013a19b40008211120e19746d080990066040c20787170a5a0e941d486cd104e0a4c3fe4103874a3be2070c6a5019700241d383a911a600e447b4033874a0e9c1d480cb006623a2065c211120e053c10880010ae6158404e866d07523c24026c1031e31000604e88ef0002059c483814f000203842b98561013a19b402681910752032c7854191801202741d383a907aa0f4c1fd40cb81c2000406585730ac202743368191081201340048907074e0ea40e388d5007206a20e3c3a5074e020c20e404d8ae6158404e866d00520e8c00b83a9038e075422e804d1de90756014801707523c2c235804d1cdd071e04e8029002e0ea4234846308de01347364191874a0ea40c8846908c63bea0c8c3a507520752000c0e1019615cc2b0809d0cda0e941d383a90002071c0c8820b0a921be420e88e90812075677e845d1dfd064647f80011212071c0c880cb0ae6158404e866d120e0e941d383a909ee3bfc785840903520f2c19880330d4210b442741a9835210dc4874001820600020d4c917122610c448681a90972219a000c0cb000215cc2b0809d0cda241c1d283a70752242428c88f70e2e197435281d5086e23cc5f78033096e2314474840d070619fc199840b0c3507560008907074a0e9c1d48efd1b62102447483cb0066130448188f3081a0afc3ea908c81c300241d383a901c2241c0a785730ac2027433683a3074a0e9c1d48ee71de223dc21b88e9006623ca0b3c009013a0e9c1d4841711a5032e2b98561013a19b448383a3074e032c0a78eea819700241d383a901c215cc2b0809d0cda0ea41d381c71e0a032c47b843702cd032e2b98561013a19b41d381c707523c1422e8519019506a633f81a8838f241c0a7c65d1211040e00483a70752038601c88d281970e8c1d383a91dd23c0c2318f0681330e9c780404d898204ca022c7f1120d002648381030e2e1a9c2b98561013a00243368381074a0ea40268099079e23bc47b865d0a5213c40f18bef11e619f439f80450fba1f643c685471036209c15f88010d2e1b2448185fb0b6a1774316409981322202026c1030d4e02640048353120e02742b98029029e221c44183d30cba032c07082e7082a0b84026414f91fe053c0c88103013a241c1d283a911de23dc37488f317de07520a7c1030012241c04e83a5074e0ea447788ff0a32306c37f81f917de071c0a741f9874e0ea404e80090a32306c483810311de23fc06580e10052078c1f9809d0985078e483810303ab0184462414f8052007c0128017074a0ea45f784ad118a053c06f81a986661daa065c6a70406179a04cc19f0ae6158404e80090cda241c01483a3002e0ea406580990a42040c35388f711de07e438d83c5026612dc47941038012242204cc00901321a9c48440cb921213f447740998352067c0128017074e0ea408180cb0dfe139c04c80b70a9d040e1d383a90dea151c26f40cb835200241c08907013a0e941d383a903aa416427384e90e020264065890911de23a438b865d0a5a19d4366826510263fa445c8603020620c45f781c68133061404e8009120e00a400f8025002e2424477884f0e2e19740fa80990982037a0eac3a50752077c25681e30a62) (q (ReplayFast.packedGroup 6 0x8a455240a383ba079482083af037d00fe0f4823a803f2cf42768b448017002c0cf81f9097e007c08a852f007e2dfc0518161167d028e297803f00162aac00f8115014502f61788cac814714bc50381410a6614bc5b781430a622ddc0c381ef03ba1d0c045c0a1014603cc4cf403f8016067c105801f022a1bec0ee8531043602942778b7915522814392815d063e0b047b08b3c8017007c08a852f0a62022c005803f170e03040978121017a02a46cd81430a6214d40958b61168a109c3dc412b83fe13b41cd8b3c824314bc55582c1167d03062978531034a2ddc5c184f116cd00fe04580c1007d03de2988cc71966124c65f40c1803e04bc00580f702422a940608b68824314c40ea403f8116007c0d7848d09d2007c04581af091604ac22d86c10e061bec29885350dce330410881b706de0484173803f198e32a465982eb197d00fe0ab82f11b66357401f8d9082af312c68e8d191a26055c262818c835f007c00580f7022a14cc29881af03ab13ac5bc8aa905822cf20d7cb6916c6280459c8725028607fc1cd40f78a5e2dfc07b8b3e82c314bc50381fd0a662dbc0a18727073503de29782c11555002e297816116fe14d45ae85fd003e04541b885f501ee2e0c5f38719036e31a400585b50a5e14c45bb86a50a662dbc2928b810cfa197c2d141618a6214d40d7816116b613b41b88b60835f14bc2988371170d0586392842702c106960d284f709d62df20d2cb6b09da2d920b0c01f0df607747b0831f0a620dc46cd811502ba05f4054415d82860572054cdc31409022e00f81150a5e14c410581f914a228c4529821b011612fc4e8408b8a5e2944392808b028605740a082c1148d007e27481dd03ca007c0df80a914620af452941418df607740b040a989d207940ee801f037e050429880a903f213bc08d84bf1409050627481e503ba007c0df80ef015214bc298853516ee29440d3814119821b8462b8c6b098a317450982f31895050605484e903ca077400f81bf0a5e29440d3820b16fe17f407787030df61b9c6348b810e3e050430f803a828314cc2978b6f09d207940ee81bf03f22e0433e865717a614c45bb85250b6a11dc2d184c718b903be2978531018e2e0c5bb84f514a1031e0778a5509da293a054c4e903ca077400f81bf041614c40d7801f187a02a42978aab005e163c2f985d30a7100be1e08c9a803f14bc00f80c7193631bc0178289155500be0638703003e1bec27481a50dce14c429a8f69190e07540a08b79098a00bc64741d5818e14c410581af8436322a0a0c7030df613a43738c6f0cae326c299853506e20a245538aa31526109c0a08aae834b007c0638c9b0a5e14c429a8b8701ee08042f08b61084e322a063c0c7005e284c02940ef89de13ec5be40c7803e14c429a8f690a5e14cc292821f01de2f6c6c78cbf018e2dbc5558b5d16ee2dfc5c08283098e1c7c2fe867d05de34044188d190f120d6c7a98b32818f03bc29885351ed21c0c00f86fb09d206bc6c781a50dce32fc3348657018e162c105821b05de346443481d4818f03bc29885351ed21c0c00f86fb09d2363c0d286e7197e195c297837103aa031c30083390512080a0eac5330512075455381411525069629885351ed214bc07b8b87040217845b084271af903be00f821f0a5e14c429a84c516f22ddc5ad8aa9084e03bc5be85e11b3d03be297853116ee14cc5b684e90e061bec373865716f6050459e8371149e069419e80ee843f13a438186fb1b5e087c3738657198e089429782f505122aac101c5330a6a2a9c5518a93155a2abc101842701dd089638186fb09d21b9c66383710b160db43a982ef1a39087e29785310a6a03dc5c382010bc22d842138d9484032aa42768ab0835f007c29881af01b636bc1008daf09d21c0c37d86e71b661b1c2368b6a840314c406d8cc7040211ac28e8d4a84030a2455241af83f214c429a8f690a5e36042308b65154a2d9c5b484ed16d60dc4060c2c11671007e29885351ed214cc15a805519b2007c82080c10296036c6c882fb197d052e6d982fb198d036e262846116c903062988c87191e124c63e405580a6015464e405381b6154200fc5f509d20ad4112836f035e0dc429885351ed214bc24b859707be12fc2f9803b0152080400f814b0b8202240fd80c7062607f406084490f26206c11882fb0cb632fc6638ca500a60e7c10f9094846314cc2988d911b6629f47a5422583f20ad4274858b0a6214cc1088459092e0f8405a81ef03ba03d210dc42714a613bc5bc41f98a6207e410d84f90c1d086e52784eb149508462b6855f0be5080610080a8841714bc298853516b62d742778a488403368c17d8cc283f715f42c08cdc83f314bc528852f077a2d9a052c0a5011507d61aa82fb05c9078e020903a83ab2ec455741d1993e32bc11c41cd870e1ccc32541b5836a17a20e5c7330dea1cac26441c7844e088c4498fab10b506a6034844083271e1c0e6400784563e3c2d4800683230da40f882971fa904b62d5812c800300041674005800200120bdc0010ec5059e0009032825300040944073800201ca03bc00100ed05960008fba82ab000441a415380021ab20a7c00102a905260008148828f00040a9402b800200aa09fc0010aed040e0818f1e826f381417d8e2482671d9470c411d800201e40e880f28207) (ReplayFast.packedGroup 6 0x2f404dc3610136038a0c6c1db03da03d2060c0ef018217da0c4c4a907cd02460488ca2830f16c41fa418598ca257a0b3c23b02ce053c0044163803605ea0b0ce351d220bcc742415d8b2e17da059c0490165055e083802a82ab1b5402a414b8dba0df20a2c6f70e0e18ca0a0c28904fe3a2a002c00509c904e6358819c825f015c83e412d83b24052095c20700a104a610680c90011019e033806300110486020807d0ccd047e1b38008822f045c08f8e6f08d2397a08fc45d08be398a08bc2d31ce1045639085431e520eb2086c387061e0c3405f809b0011001e00381908203001c0e640fd800e06a207dc00703c503e6003812c81ef001c3e840f3800e0c12077c0070761036e00383648187001c10240c1800e0eda05fc007052900060038000817b001c61640a9800e03e2052c0070201000e00380028147001c3e6409f800e0fda047c0070251022e00387ce8113001c0474081800e192a038c0070c850176003823c80b3001c1fe4057800e10fa02ac007091d014e003864c80a3001c5d3404b800e043201ec00700b900ee003829c806f001c0aa4035800e3e3a018c0070b8900be0038f30803f001c35d400b800e1c4a004c1f1000f00bc003803700a600d400f808b18de03f466e84670016015c1d080550a6214d400483e507c2012c01d8cb31986328404481fb007a16e410e80590f361cdc3fc8739010217040b18405197d00260458c6f006a007c66e846700ae001c01b8bf900a200c404f80710e8a1d2439c87a5001232cc24183df142e00ec6618705197d01c603880e51985027e0458bf9006a0154017815b04921042045c3c707ca094c04540578a6614d402b809f1f720f641ed80fb0486022a02bccb900ae0f641ed803b049e2fe204fc03519020bec6bc408b806a30dc17d8bf280970efc017c02f006a34f40458d0f000e00dc65682fb18f2041c0dd809f1a5612440258138813f00bc0528d390df607747b080a319fa001c01b80351a7a32b417d8c79037614c4299808b1a1e33646988463013e31343ba835306e5027e0178cad0116343c01a8d3d05f631e40838007013e00da052c02f000e00dc01a8d3d195a0bec6698c78814700bc01a8d3d195a0bec63c808b1a1e0d6c003803703761bec0ee8f6106e5027e2438e3e81170b2c003803701163e0c02a408b800e00dc0a2802f011602f469e408b800e00dc029c1bb133100d600380370a5e14c424283ec805f00bc00380371f0600d466e82f918dd00d617a82f7193900be00383bb006d00b615d82a91311007e298853300aa33640a58c8e801718e431d8cc7142632a2003c5310a66002c66c80070a5e007c5bb8aab0a6a00b47b481a10512028a005c0070a5e14c400f8b77155613a438186fb0a6a002c37380c1005e022c7b4802c805f001c37d870309d2002c37380c10bb6022a005c5310a66002c23b873a8017001c2978531003e2ddc555800b005b00b4017809f0502335c1428ca4805f068414680a28017002c2978531003e2ddc29a8f69014600bc2628d1d036e0bbc647402f9a3206dc1778c86805b31a46218c5d050613141f5400b8a5e007c0038aab0a6214d4016800b013e3da45c7402d803e14bc52881f9000e2aac24080350b1600bc0168c42805f069c017402d9a3630f2005c52f0a62007c5bb8aab0452028a003c01f0016014c2ca80a50152030c003856d0059001e29788fb000e02fc58f40c38e0607941b78c4906d1001e2ca87110e0607ac37d8709063a001c0b2866e817f14bc5558b33059a08a465440a980a61b8407740a5a0aa014a051ccbf098a331a045c52f0a62007c0458b7680a714c429a8cc100a6028c060408b8116015423c80a5098a36441788d18814b36cc1788d1c814714bc298801f16ee2aac114808b997e13146638a1308f20152029c52f003e002c0ee8053063e0cd42c38b3e80a7007c297808b140e014c297801f155608a42508c6e80a7007c29785310a6a33045bb8aab0a6608a40298cbf19b213140a5408b8d8214bc298801f16ee23f447c853516ba2aac2998b6f0a4a050c0458a5106e20dbc59f8b3306fe07f419b86ab0312030c57b80a3023e045c0298123059614147a987e30f1602fc0e940a38a5e14c45bb81890d5607f41bf853316de050c386852507de06c40c98756811714cc297801f16de050c2988b771556061c045880b066e050459f408b83de14bc0ee808a803f002c00f80ef014a14c405180a9041603dc06d8115149e050c0f781dd06da2cc40c281210852267408980f3063e028440541218a620454554822919850456005801f041613bc08a40c38702030c3b68266822b1c340f786fb03ba18d40e28a3112a202d4214847d18b103de0a181ef03ba1ca419b85450ff610a45f1901912a1036e2098a468153376c4e8401f8146002c29880db01ee02a418f81dd0a620cdc2c3801e81ef036c05183710685036e29880db06e2080400582bb0552043c07b89a509da2672087cafd09da2bd206dc00b01b60ae4162896119c603de0f786fb03ba07147ec40db81462a4c1a882291959028e25f8531034a14d408a80a31966036c07b8cc7199a027c7b4845d19ae329462182851549036e299853119c2284c39d810e814707e427487030df614c450b80a3197e1b9c6818495198e036c6374115822a13ac1148aa8822b)))) (q (q (ReplayFast.packedGroup 6 0x2b40089077013a01dc06f80cd00220dd43678369004a2bac1a5800d0646197c0c940ed819618c406580ed0bda17ac12d80ca81db032c07681038e66408c3ff816a81db032c1bd80df8bda17ac12d40d58e560dea066c6f501bd032e008804e814b2c0c5218b0504da2c02010c02101a902460078a0d00cd01ee03886730ab61a3a01fc067046900f637f835f063900de07682891721004601b8011007a182c430807b0122408c01f40918e56018c36a803080f718c401e403f807a182c0088fe51eda03340f38037012202941ba80cb00f605ec0128181007d032e1a88ab905761332052c037002200f443081e91f250246008803d1eda033401b8fe50c7d00f6600803d010600dc1b8801107f209e45c78091014900f60418011006e17d478e80cd07f218fc5c74037807a06b401b406f845206741308dc904fa376201bc083006e00f4037809106e21cbc0088fe91e3a0a440ec80cd1ec20d24049811b171e0eac0d840918e5e00441c686d501060a8478e800b03b20c3c7b0406f807a00dc00885f500de0b840658083020e3c740428047171d01be00880831fd2024c0418011054200f478e8fe9019a17d45c783ab0362046c091829101b20dac05984b103a5018e305828f002a0e342f5872b0bda1b5402dc1b7001500fe37f835f063100f6008803d1fca0f0a01ec01107f2188201bc011006e020c1508f1d00c600f4399806f007e024201ec03d002200dc0418f1d0542018c11d855b0ace03340f3820f00b60e340528b8f0756060c0d88395097e0364339812505220dac07b8126814b0294397803f8daa03e201bc03d0022016c4128f6d10c2018c11d855b0b62159c1c68103171e00dc008803d00b620944308f6d00c600fa081c03d0022016c4128f6d019a079c0ec83ab0696060a02dc38d01921a4c106805b201d03e61c682a11e3a018c0f140a586fa09c43dd407f80c608ea01ec011007a020c1508f1d03b2018c0ee823b01220df403f8b8e812300fc037407f8122004404182a11e3a018c11d855b0ace00f40ec81dd00fe09640e1866f05c6197c0cf4091802200f403f808f86d602d203fc38d01921a4c1098f4d00b70a8c052800f0366024201bc6d5006d00f61a7826a8023023c09880110106016c037807d007a0dc4090819080870af45e3403d811e004403e8131010609e402d806f007a0de4397816e807b01f41b681908023023c098805b007a020c0b18007010601bc12c807f0022010402181af01f20dac1b8827703860a9c32f810281f3024c08d829081270aec15e8948800f020c0b1828f002a0e34064821300f20a9408687af0dea1cbc003800106f1001e119828f002a0e341ad826f06c2053c003403d811e03e4098820906d600f402d809303dd058e00c8162812704c404780f904120dac7bc803d851e00541c680930366088407d803d0aca175c06481e5054903e60cc80f900b607bc098419981f23f7409840f9811e024c58c408f82620a3c00a80f9041e020c0cc83e30692032c0a6906f1ec2023c0dd41998262016c07c808300de06647a681a706e206420d3c13100b603e4041806f03323d34148820f034e1cbc7b084bf02fa036409281ae834f3d340c8c4bf0321066604981a70756026409880f90106083c1c6819906d606cc11085650ada12e4347800b017e167c09684248333069c05a40f9826203e47a6805b033107c615d82bd180d07be041806f064a0d3416f41998c62172431b82b70c2d03e60d3809301660f9c0cc80990262020c0f781e7052e03e437b8395063503e61c6800b0d1a03e20f7c1a7010604c41c682a5016a08241b581b303a60624004410d872604320f2c0ad02cd0666098805b03ca06640ec829b00de077405a81c304b20dac110865f0ada0a9c171819e83bb1cbc3eb419983ba079404981990261079619381dd82620e3414b89f5034e077402483e683bb17a40da836b03660884004856517f5069e7b28131980218c402dc38d0ba6026c0f286dd0daa1b9437081ef06da0dc47c580e309ca004400c802103ba084461f886900b6165c00581f703c6061c170868d072e04c422c81a683df079412b8c0083db0a3c00a838d00160a940db85b1047507960f285f5035b182c81141359292046c0f9833b0e2e197c0d68e4505d22f1c09a84af137d067e192834d033e3a9c76b87550ea1079604d837506f609bc2fa81e903ca0f0a0f5c4b90d1d07961478015071a032410387db0012019c11d814f015a0aaa0eec28f002a0e3430585ed03ba1eca0f1c035047507760058035036e08ea0d4ce9f1d36102474e416188d611bc76a414182823ab42368eb0828311ac2378eba822f0a2413f8160814f029c236846b1dee0a2475840a7828206a47864095814e38f408b82ef0129076e2e781d58d6e04fa0b1c00f02c501864dd89b9131601844c741d387ce07362108fb8838b020424b40c7818e1f220dfcfe90df21eba0ddc72f06f103e61c680f91ed506de3458687027d05261478015071a09bc1b08149001106463388191020506c618382b0835f14dc701828b1c8506a6237846d1de5069e24b84c2834b1a3c00541a183ee0a820cfce2b050e3a9a0cece8d04fa38520c9cea704f63b4209bc27b050e04da0c8c193032226e41618bbc8327199433189cd05862f420c8c453058610ea05ec38d1e3a) (q (ReplayFast.packedGroup 6 0x10c0508005001a00dc31580071ec207647b682dd130e0d1c55c4043806e0034050858f070e013c024809b0726022c04b804301c5013e02480370ba602841c3800d0c5218ac2c780070176161c0eb81d91c6e16a409f8053009e06dc18c404f8142012400680370b1e174c0218090809300dc050800d0b1e4094021c36d1891004e2c785f6800b00dc00686290c56163c0038013091202cc1d5804f0092010c002820f0772161c05e80cf0efe023c0d0400587b21d34828862b009e0e34314858f0176021c3fa8f6d10c2161c0f081e7019e00143bf818700c6035401780ef016e1afa027c5a70b52015a024c007006e00342c7862b0c52004c027804909120eac05d806f1eda21840f080a5019e1dfc03180d506e901be0038037001a163c31586290026013c02483e509120eac05d85d301c604fc06f86870696026405280cb03da003c0da404f8e9a013a024c00d000e004c1c683d90b7600dc3148489075602cc3a6862b0b1e02ec0438f6d03ce01bc077813f0092028a037c007001a02fc03785b50cee011415d8990810f174c04c813f02da012426140578126000a027d0270169004e00380370e9a0034314862b0b1e41dc18183870026083c1dc8f61130e05f42dd83df097e015c04386630d32050413d81611da5004e0038755001a001c181803707be0f643a690510c5218ac3fa8f610026040405384c317de0d32009c00d006e18ac18180070c520e1c03b85bb0fea3d842c789870176059409f80b5002603bc1b5809f069a3e1418781a3018a013a05bc0a70147028c26140a7870e040403884968127026443040778082270c03b408785760aa44be40438ba2062a01bc007001a02dc01b83e50c2e024c31b4037801a02dc01b8007104a021c12c8083041e26142da848907560f9426083df097e010c06c872101960c7c331869d103e1fcc7d28291037a0dc41b586710442029a065c0a5030606e415240c58cbe00b205fc00705760b42052c3e5025900de01b8007001a0f9431b80b70c2e024e07282bd1341010e0038042812309dc3d985a90c9d019e7b68861019e1dfa01bc00d000e020c1f280a1070e029424483ab00ce0e4c04982a1006e16a40488bff016e3d7c08b81f504a63b0205bc0a101a60292049c0a100ce0e540528387001a001c04c805501a609640438f5f04420dac1b68291038608a415d82bd0269019e0038083014a12241d580a1001a0f940338f1d01c207642c3809280cf00340508397000e019c0498259010e08841b5836d0522070c15e8bc703e21d72052c00701061b1440180a1800e0f0a03bc7df018901be15d800705722512033c7330f31015e33886d901f5012603881c4802b163c08c8fa30dba0d5c1c38076800f00341f2800701e100261038376800f00340038009041a019c1c383490106005402480c9054a12242d485e50efe015c00780b6809300340338387000e0e54024806f00ef01dc08c406f8012001c033800d0092021c24e83491f1a01f4184404980123f14003800900ce0d241ca8387001a01bc2c785bb00920dc407a404980de00240e082d5001a01f40b882ad0b7613042c7800700ce0d240418395070e083405080bf0dc21b941b680b70c0a162c00280f7008e012425f80db0552025405240bf80de0024006807d055a41dc2c7800700ce0d241bc85f70b1615b42e783c880df02ac033404f8452288a004c007009e0024041848901920e34041834d054a3fa418780be80af081c0d980ad00ae059a027c06f009d01de0aa8f3a807b01d480440259ffa00ac01e802480df0034065858f000e0c7c03781bd0366409c1a883710a0607a405882d5000a0aa457b8afb13de2bf4087816880df003406586290c5641dc2c7800700120e1c1a680770c0a16ec06a83790daa01ba06ac1db01be0c2c1b440cb801202ae041880280130d44003c00d00ce044c04387af0df2084c1c380ab019206fc152848904ee16a41b0800917f6001c7b240ab801a0f940068067022604ec08c8087093a032c12e803680cf0c0c064838d013a003406a8207015606cc05680670fb6300206ac00d01aa163c18181031fd23f94335410386060354082800d0b1e17cc06a809906060414006858f0192182c315907d03d9035660080d50605019e2d4806702cd035606a8f4680ef2f7c156407380e601dc7e040fb80e219cc36884b1034901762d4805c81db037c1ba40a7814e06c2070c0370196057c0d840df8712002c00f81d480df17ac0db802e80231fa409b813304fa1a52006c011001a01bc31886c48197032c767827b1d49032e144825e80df0044037800d01be1b12062c041141a03ea037c00d002217d4041902303090036006863101950036041806f001a1b74062836d00ea1ebc36a83870016061c0fb807d04260774188837100f203b405bc089016d00561548014818b004431a8a5a80df01bc06281130be90316037800d00f201f40088a5b013a033408182ab06f60dd41038051018a01dc83a802501c1040e00881e903a208ba037c08300de408c2fa40ed81da09a412a824b04fa39da037cbd7001b032c31880cb020617ac008800d12ee0db41398371016a01ba081c0cb00220034081897681eb17dc2b681eb01dd03b60ce827b050e3882006c0cb0c6203c407680cb001a0dc4081400d819603b410381b301ea) (ReplayFast.packedGroup 6 0x5c1a4837b1ed6030a009c01f00250086010802b0b1e3124430800c805718a43158013045602342e980ef061e0072010c3e706a20d34015820906d6408c304860b0d9600e40e78189032e132c1738021021500e603480650996042a015c3510e660e1c1a6802b20a200e4261868d01de1ffc2fb403986a20e1c1a683e709620e4c1bc8215204618240e78fb9007203f2015c351070e0f9c01585230a42085c58a803c80570d441c383e7096212ec28f8393162a00ac811403d81fa00f201bc34d061e195200dc38d01f2068404d8058801f0d3411d800f0036033c0a48036807b1d9c25a81ce80770604000403983be0d7418e4037810a3c72018c0551e75009611b80250d6608ac0468237046a00fc0128019003604e2015c0fd039d009e6e580dc803b16a40bc4017839a1b2a000c3e5002e00ec000801d069a1ebc37c8041045e42840138f930912159413b836b0431007601d8007003a0d0c00b80e901d600041a6804106ae17e404190a3004e3e4c08e84890b62012c01e83571f2600140368099005600c40a58c0a80030e2c00b80410072020c022800700ea03a401b87af0dee0c5c0008219006900de00b804501d203ac003808307b600141c5806d068617e41ab8fe9023a122401b815101e6010a022c38b008900e61c5801706a201140748039008f001c01a404580ee005a021cc0b005500f60a383db095900e604183f9021a072201bc03702ed005e00b803900763f7401a403b802e00a201cc0171071000e00189b1007500d6002824680530014014402f86762772016c38b00b500ae54e8adb13d20174565402992c20b245564027a146017c85080c90545008e36585b3004500961158034802f0f9400b80832045005e1a883e50022408c02b822e8023001c0028244801b00144b840098e663c3a003c011041a005c0148007012600342d480090e7a018c0cd820d0085003600b8007002200a4049811302b6001400683210602071c1068771200602940b8803d0112011c0ab8314801b00ac6ee82491cf1001e0148011000e16a4106865320050026111802900221dfc0078019003601ca003c005015e001c1c58011029a08343b88089005200f41dc87db001a0514319831d0e56072c1c5837506f600240568024801b005c15680290b7600440138771000e0ee41c587db0c5641dc04e80d5001a0dd2003c007000a0d2c0578802800f00441068017005203c406b8171011218ac314858f000a01c4003802f01a2035c25f84b900f600b4029808109961b9404a8aa48053005c0088fc300521b2c00b80110ee218c403883e68067182c2d6402b847e094c1288de68053195400bc07d002300a400b8011000a03c40b880af0e560e2c31a86330b76003411182270c0a3e1c18a40298106005c3959042802f020c014802b01e205c415685b500220e2c00285bd0b76005c39987af0426140c4018c49000e0c7c0448c330162002c06a867706f206f484c8ff9155e2aac4ee8ab1155213b407f4017805600cc0648171002d00ce0198145005216ec015817101e200441c582ad025e08e40734033805216f400880290c560e2c2fb80ef0cee00142da804480570f94014c02920460014048882a805318c40f48005204602740488011006601e403a838b200203240008fe520460ddc137802b0c62041431a8715204603340368767000a00a42008195011612c401c8a9b13ce20b45644039818e2a4a019d02300f201d410a80110716039c0f3804e802f0dec09583748023020c00885bd002e426439884b508660f940c680c1005a1b942654017800a005c00885b500ce276c53b8a9f1536166c12481148023020c00b80050ece408c31a8a9b13b629dc1a78a9f0e2a1cac0ff822f1542013400887ef007228ba00bc005010e0e3c1a7803300921cac0418633055e16d42dd801707ca155407882ad02e2063416a812f04761f6c5388a5f13ae299c3918829047e06a2024c72b04ae0424117403380660e3c1bd401793ea0f641174011840e00f411a80110c6207a41038fe501921f6c3278bfb00a2038a008c017002100ce002838f006605d40244033800a00cc043c34106522762019c0330f92021c0028097071e12c44ee811117c601b43408048810f00140434033800a279c56b8a7f006608ac11687db14d9025e391871d15bd024e0468093049a09045fa4093811a300c1218caa812331d454f834113d501265328a93155e29e402489dc811f08ac11b8035811a00d200fc5650ada1a3c00f408b8116031c56c89e715ae2b040d58a38808b27745498045155d022e54d8a9f13b62a842e38a96810f25ac5524071897e4102037c6cb0ca9019e399863c80c73014651405d828604f202bc60b0c81013e000837a809308b4019400986b6002405440438252327a01bc38b02b2047c79c402d8b4e1a3a008c2ad04560234103868100b900362f585ed02a6016a003c6d50f0900160068037002a010c050800d000e0ee40338007001a16ec0218005006e0284315820f1ec20e1c314804f00a601c40be8010800f010c0508387006e0034315858f0092001c7b68861019e061c3bf80ef00c617da003c049001a16ec1a68007130e003402180a1070e001401b86290c56013c03886870fd200bc32f86d50059013e00389870086001401b80bb02ca3e1406287e88093))) (q (q (ReplayFast.packedGroup 3 0xa82001c03b0106003c00a800b02fe12e400983e70dba1b5432a86cb00d6008c0c3809b0005002e009800f06a21b7436a8387001600c401b40138bea003e00786e10b2a132c337400f8076003c305862900de0f9a007c00f0e5602ec36a85ed0bd600b41a5836d069a0e4c00d800c801f00ec00b86290c5616ec2c780bb001e0dec1ba834b031e312406a400f8176008400b85bb02fe003c0be84b9097e18a431583870692004c1b580f7034610e4129824901ca126c03040138c56004c1bc400f8c5218ac2c7800f06920c3c076400f8c5218ac11d8109003a006400780e2802f00841f384b902e619542d989f50d96) (ReplayFast.packedGroup 2 0xd4003800c801302ac00580090e66000c31a400b8c520ed439983b9041e0e1c32a803300161b541b8802500260162005c733077219541078387001608dc01f8263011d002e1dc86550066002400380150aca174c0054003800e0f7c001401582ba000a009c09b01f1003e03e820d0172011a005cf6d00fe)) (q (ReplayFast.packedGroup 1 0x2c00080291eca20e2002c00f0051000e008873300063d840038209016a0024000800512c200bc013400380221ccc005860b0c6a000c05580108017) (ReplayFast.packedGroup 0 0x180050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24131 : (runProg 6 (evenMask 217) (s24131,get4 s24131 0) p24131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h104 h108 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R (R Z5022 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5980,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6882,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z194,(R (R Z4156 u38 38) u102 102),Z194,Z194⟩,⟨Z1082,(R Z5349 u86 86),Z1082,Z1082⟩,⟨Z2172,Z6136,Z2172,Z2172⟩,⟨(R u63 Z3035 63),(R Z7186 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4610 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨(R Z2370 u38 38),Z6320,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3254 127),(R Z7802 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4808,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6608,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5048,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),Z6014,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2873,Z6943,Z2873,Z2873⟩⟩,⟨⟨Z247,(R Z4288 u86 86),Z247,Z247⟩,⟨(R Z1177 u88 88),(R Z5372 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6172 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7234 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z474,Z4676,Z474,Z474⟩,⟨(R u26 Z1395 26),Z5634,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2399 u102 102),Z6438,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3270 63)⟩,⟨⟨Z678,(R (R Z4873 u38 38) u102 102),Z678,Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5830 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),(R Z6649 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3986 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z972 20),(R (R Z5093 u38 38) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2107,(R Z6035 u82 82),Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z7050 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4368,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1197 24),(R Z5399 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6206 u82 82) u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3177,(R Z7292 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),(R Z4735 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1411 20),(R (R Z5722 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2477 u44 44),Z6536,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3324⟩,⟨⟨(R u15 Z726 15),Z4894,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1785,Z5853,Z1785,Z1785⟩,⟨Z2700,Z6704,Z2700,Z2700⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z5315 u86 86),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2143,Z6088,Z2143,Z2143⟩,⟨Z2979,Z7133,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z369 24),Z4542,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1282 u90 90),(R (R Z5445 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,Z6242,Z2343,Z2343⟩,⟨(R u94 Z3221 94),(R Z7670 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z586,(R (R (R Z4790 u38 38) u86 86) u102 102),Z586,Z586⟩,⟨(R u94 Z1481 94),(R (R Z5795 u38 38) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2528 113),Z6572,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3439⟩,⟨⟨(R u79 Z748 79),(R Z4945 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5939,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2768,(R Z6761 u82 82),Z2768,Z2768⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R (R Z5026 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1978,Z5991,Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z6900,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4180,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1089 24),(R Z5356 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 Z2176 108),(R Z6142 u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3061 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4620 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5495,Z1369,Z1369⟩,⟨Z2377,Z6340,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z7822 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4812,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5817,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6619,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z5073 u86 86),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z2039,Z6019,Z2039,Z2039⟩,⟨Z2886,Z6980,Z2886,Z2886⟩⟩,⟨⟨(R Z272 u38 38),(R Z4300 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 (R u20 Z1183 20) 24),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R u108 Z2224 108),(R Z6184 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3138 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z486,Z4694,Z486,Z486⟩,⟨(R u20 Z1399 20),(R Z5650 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6448,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z692 u30 30),Z4877,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5838,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6663,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z5157 u38 38) u102 102),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2115,Z6050,Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z7067,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4454,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R Z5404 u86 86),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2302,(R Z6219 u82 82),Z2302,Z2302⟩,⟨Z3198,Z7394,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z539 79),Z4748,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,Z5735,Z1426,Z1426⟩,⟨(R Z2504 u104 104),Z6547,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3359⟩,⟨⟨(R u15 Z730 15),(R Z4901 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z5864 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6714 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,(R Z5320 u86 86),Z1038,Z1038⟩,⟨Z2153,Z6096,Z2153,Z2153⟩,⟨Z2997,(R Z7152 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z380,(R (R Z4592 u38 38) u102 102),Z380,Z380⟩,⟨Z1287,Z5461,Z1287,Z1287⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z7744,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4794 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R (R Z5799 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u79 Z752 79),(R Z4949 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5947,Z1871,Z1871⟩,⟨(R Z2779 u38 38),Z6776,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z5031,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,Z5996,Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6905 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4256 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),(R Z5362 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2180,Z6155,Z2180,Z2180⟩,⟨Z3073,(R Z7201 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),Z4634,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1377,Z5505,Z1377,Z1377⟩,⟨Z2386,Z6411,Z2386,Z2386⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4850 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1629 u30 30),(R Z5821 u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2569 113),Z6628,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R (R Z5079 u38 38) u86 86) u102 102),Z960,Z960⟩,⟨(R (R Z2052 u36 36) u38 38),Z6024,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7036,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4308 u86 86) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6195 u82 82),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3153 127),(R Z7256 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4708,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u20 Z1403 20),(R (R Z5675 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z697 u30 30),(R Z4881 u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5844,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6669,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z981 20) 24),(R (R Z5161 u38 38) u102 102),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z2130,Z6067,Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z7100 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4478 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1242 26),(R Z5409 u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2318,(R Z6224 u82 82),Z2318,Z2318⟩,⟨(R u94 Z3210 94),Z7433,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4759 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z5747,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2515 49),Z6558,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3395⟩,⟨⟨(R u15 Z737 15),(R (R Z4912 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z5872 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6735,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3718⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4110,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1070 u86 86),(R (R Z5325 u86 86) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2159 u44 44),Z6106,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3014 u90 90) u124 124),Z7169,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4598 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R (R Z5474 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2354,Z6272,Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z7758,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z599,(R Z4798 u86 86),Z599,Z599⟩,⟨(R u94 Z1542 94),(R (R Z5804 u38 38) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2536 113),Z6591,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R u79 Z757 79),Z4980,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1892 u38 38),Z5959,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u86 86),Z6792,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z5038,Z811,Z811⟩,⟨Z2019,(R Z6002 u104 104),Z2019,Z2019⟩,⟨Z2859,(R Z6916 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),(R Z4270 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R Z5367 u86 86),Z1168,Z1168⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨Z3093,(R Z7225 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z463,Z4658,Z463,Z463⟩,⟨Z1390,(R (R Z5617 u38 38) u102 102),Z1390,Z1390⟩,⟨(R Z2395 u102 102),Z6420,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4869 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R Z5826 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z6640 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5084 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2095,Z6030,Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R Z7043 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4336 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R Z5394 u86 86),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6200 u82 82),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3164 127),(R Z7279 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4716 u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1407 26),(R (R Z5718 u38 38) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2468,Z6488,Z2468,Z2468⟩,Z3318⟩,⟨⟨Z715,(R Z4887 u124 124),Z715,Z715⟩,⟨(R Z1763 u102 102),(R Z5848 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2668 u36 36),Z6695,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z985 20),Z5173,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2135,(R Z6076 u104 104),Z2135,Z2135⟩,⟨Z2968,Z7106,Z2968,Z2968⟩⟩,⟨⟨Z357,Z4498,Z357,Z357⟩,⟨Z1273,(R Z5414 u86 86),Z1273,Z1273⟩,⟨Z2331,(R Z6230 u82 82),Z2331,Z2331⟩,⟨(R u94 Z3216 94),Z7596,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4784 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R (R Z5790 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨(R u79 Z744 79),(R Z4939 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5915,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2744 113),(R Z6749 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4128 u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1075,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1075,Z1075⟩,⟨(R u108 Z2166 108),Z6124,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3019 63),(R Z7176 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,(R (R Z4605 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1304 26),(R (R Z5478 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2361,Z6290,Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z7781 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z605,(R (R Z4804 u38 38) u102 102),Z605,Z605⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5808 u38 38) u102 102),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,Z3564⟩,⟨⟨(R u15 Z762 15),(R (R Z5003 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z5964 u82 82),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z6826,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R (R Z5023 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5982,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6884 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4164,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1083,(R (R Z5350 u86 86) u124 124),Z1083,Z1083⟩,⟨(R u108 Z2173 108),Z6138,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3037 63),(R Z7187 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4612 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z5490,Z1363,Z1363⟩,⟨(R Z2373 u38 38),(R Z6322 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3255 127),Z7804,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z612,Z4809,Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5813 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5049 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),Z6015,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u24 Z2875 24),Z6944,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z261,(R Z4292 u86 86),Z261,Z261⟩,⟨(R Z1179 u88 88),(R (R (R Z5382 u38 38) u86 86) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6174 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3124,(R Z7235 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z475 26),Z4684,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5638,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R Z2400 u102 102),Z6440,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z680,(R (R (R Z4874 u38 38) u102 102) u124 124),Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5832,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6652 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3988 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),Z5095,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2108,(R Z6036 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z7051 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4434 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1198 24),(R Z5400 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R Z6208 u82 82) u104 104),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3189,Z7329,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z519 15),Z4738,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1412 20),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2478,Z6539,Z2478,Z2478⟩,Z3327⟩,⟨⟨(R u15 Z727 15),Z4895,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),(R Z5855 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z6706,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4086 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),(R Z5316 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2144,Z6091,Z2144,Z2144⟩,⟨(R u26 Z2981 26),Z7136,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z371,Z4544,Z371,Z371⟩,⟨(R Z1283 u90 90),(R (R Z5455 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨(R u94 Z3222 94),(R Z7671 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4791 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1482 94),(R (R Z5796 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2529 113),(R Z6574 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u79 Z749 79),(R Z4946 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1860 100),Z5942,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2776 u38 38),(R Z6762 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5027 u38 38) u102 102) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1980,Z5992,Z1980,Z1980⟩,⟨(R u127 Z2841 127),(R Z6901 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4184 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1092 24),(R Z5359 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2177 108),(R Z6144 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3062 127),(R Z7198 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4621,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5498,Z1371,Z1371⟩,⟨Z2378,Z6344,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z7839,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4831,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5818,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6620,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5075 u86 86),Z917,Z917⟩,⟨Z2040,Z6020,Z2040,Z2040⟩,⟨Z2896,Z6981,Z2896,Z2896⟩⟩,⟨⟨Z275,(R Z4302 u86 86),Z275,Z275⟩,⟨(R u24 Z1184 24),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2229,(R Z6186 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z7251 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z492,Z4696,Z492,Z492⟩,⟨Z1400,Z5660,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6456,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z694 u30 30),Z4878,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6664,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5158 u38 38) u102 102),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z2116,Z6052,Z2116,Z2116⟩,⟨(R u113 Z2952 113),Z7080,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4458,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R Z5405 u86 86),Z1235,Z1235⟩,⟨Z2304,(R Z6220 u82 82),Z2304,Z2304⟩,⟨(R Z3199 u30 30),Z7397,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4749 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5738,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2509 49),Z6548,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3372⟩,⟨⟨(R u15 Z731 15),Z4902,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),(R Z5866 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1046,(R Z5321 u86 86),Z1046,Z1046⟩,⟨Z2154,Z6100,Z2154,Z2154⟩,⟨Z3008,(R Z7157 u104 104),Z3008,Z3008⟩⟩,⟨⟨Z390,(R (R Z4593 u38 38) u102 102),Z390,Z390⟩,⟨(R u26 Z1290 26),(R Z5462 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2349,Z6260,Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z7747,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4795 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1529 94),(R (R Z5801 u38 38) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2533 113),Z6586,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u79 Z753 79),(R (R Z4950 u86 86) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨Z2781,Z6777,Z2781,Z2781⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z5032,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R Z6910 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1133 24),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2181,Z6156,Z2181,Z2181⟩,⟨Z3082,(R Z7217 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),Z4636,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z5507,Z1381,Z1381⟩,⟨Z2387,Z6412,Z2387,Z2387⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z656 79),Z4856,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1644 94),Z5822,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2570 113),(R Z6630 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5081 u86 86),Z961,Z961⟩,⟨(R (R Z2053 u36 36) u38 38),Z6026,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7037 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4310 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5390 u86 86),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R u108 Z2272 108),(R Z6196 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3154 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z507,Z4710,Z507,Z507⟩,⟨Z1404,(R (R Z5676 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6480,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u94 Z705 94),Z4883,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1736 u36 36),(R Z5845 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5162 u38 38) u102 102),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z2131,Z6068,Z2131,Z2131⟩,⟨(R u113 Z2958 113),Z7101,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4480 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1251,(R Z5411 u86 86),Z1251,Z1251⟩,⟨Z2326,(R Z6226 u82 82),Z2326,Z2326⟩,⟨Z3211,Z7452,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),Z4761,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5750 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2517 49),Z6559,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3417⟩,⟨⟨(R u15 Z741 15),Z4913,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5878,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2733 113),Z6745,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3719⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,⟨(R Z1071 u86 86),(R Z5326 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2163 108),Z6108,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7171,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4600 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R (R Z5475 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2355,Z6280,Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z7764,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4800,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2537 113),Z6592,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨(R u15 Z759 15),Z4988,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5960,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6815,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5042,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨Z2862,Z6929,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z5369 u86 86),Z1171,Z1171⟩,⟨Z2203,Z6164,Z2203,Z2203⟩,⟨(R Z3094 u44 44),(R Z7229 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),Z4660,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,(R (R Z5619 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2396 u102 102),(R Z6422 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z4870 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5827,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6642 u104 104),Z2594,Z2594⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5085 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,Z6031,Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨(R u24 (R u20 Z1194 20) 24),(R (R Z5395 u86 86) u124 124),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6202 u82 82),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3165 127),(R Z7289 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z511 u90 90),Z4720,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R (R Z5719 u38 38) u102 102),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2469,Z6490,Z2469,Z2469⟩,Z3319⟩,⟨⟨(R u94 Z716 94),Z4888,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1765,Z5849,Z1765,Z1765⟩,⟨(R u100 Z2679 100),Z6696,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z986 20),(R Z5185 u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2136,Z6079,Z2136,Z2136⟩,⟨(R u26 Z2969 26),(R Z7111 u104 104),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z360,Z4512,Z360,Z360⟩,⟨Z1274,(R (R Z5415 u86 86) u124 124),Z1274,Z1274⟩,⟨Z2338,(R Z6231 u82 82),Z2338,Z2338⟩,⟨Z3217,(R Z7617 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z565,(R Z4786 u86 86),Z565,Z565⟩,⟨(R u94 Z1478 94),(R (R Z5791 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2525 113),Z6567,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u79 Z745 79),(R Z4941 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5922,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2745 113),(R Z6751 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4140,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1077 24),(R Z5345 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2169,Z6131,Z2169,Z2169⟩,⟨(R u63 Z3023 63),(R Z7178 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4606 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1308 26),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,Z6292,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7783,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4805,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),(R Z6602 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3566⟩,⟨⟨(R u15 Z763 15),Z5009,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,Z5968,Z1912,Z1912⟩,⟨Z2806,(R Z6866 u104 104),Z2806,Z2806⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),(R (R Z5024 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z5984,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6886,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,(R Z5351 u86 86),Z1086,Z1086⟩,⟨(R u108 Z2174 108),Z6139,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3056 127),(R Z7189 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z5492 u124 124),Z1364,Z1364⟩,⟨(R Z2374 u38 38),Z6328,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3256 127),Z7807,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4810,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6616,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5051,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,Z6016,Z2029,Z2029⟩,⟨(R u24 Z2878 24),Z6945,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4296 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R (R (R Z5383 u38 38) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6176 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3127 63),(R Z7236 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4688 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1397 26),Z5643,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,(R u63 Z3272 63)⟩,⟨⟨Z684,(R (R Z4875 u38 38) u102 102),Z684,Z684⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5833 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6659,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z974 20),Z5101,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2109,Z6040,Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R Z7052 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4436 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R (R Z5401 u86 86) u124 124),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2300,(R Z6211 u82 82),Z2300,Z2300⟩,⟨Z3191,Z7340,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z525 15),Z4740,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1413,(R (R Z5724 u38 38) u102 102),Z1413,Z1413⟩,⟨(R Z2479 u44 44),Z6540,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3351⟩,⟨⟨(R u15 Z728 15),Z4898,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u36 36),(R Z5858 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z6707,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4088 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1023,Z1023⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨(R u26 Z2984 26),Z7139,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4548 u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1285 u90 90),Z5457,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨(R u94 Z3223 94),Z7685,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4792 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1483 94),(R (R Z5797 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2530 113),Z6578,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3454⟩,⟨⟨(R u79 Z750 79),(R Z4947 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5943,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2777 u38 38),(R Z6763 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R (R Z5028 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨(R u127 Z2846 127),(R Z6902 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4188,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R Z5360 u86 86),Z1095,Z1095⟩,⟨(R u108 Z2178 108),Z6147,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3063 127),(R Z7199 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨Z2381,Z6402,Z2381,Z2381⟩,⟨(R u127 Z3260 127),Z7851,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4836 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5819,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6623,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u20 Z922 20),(R Z5076 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨(R Z2906 u104 104),(R Z7020 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z284,(R Z4304 u86 86),Z284,Z284⟩,⟨(R u24 Z1185 24),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2241,(R Z6188 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z7253 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z496,Z4700,Z496,Z496⟩,⟨Z1401,(R (R Z5672 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z695 u30 30),Z4879,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5841 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6667,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩⟩,⟨⟨⟨Z88,(R (R Z4014 u38 38) u102 102),Z88,Z88⟩,⟨(R u20 Z978 20),(R (R Z5159 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2121,Z6056,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z7081,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),(R (R Z5406 u86 86) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2312,(R Z6222 u82 82),Z2312,Z2312⟩,⟨(R Z3200 u30 30),(R Z7416 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4752 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5740,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2510 49),Z6555,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375⟩,⟨⟨(R u15 Z732 15),(R Z4903 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),(R Z5869 u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z6729,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,⟨Z1048,(R Z5323 u86 86),Z1048,Z1048⟩,⟨Z2155,(R Z6103 u82 82),Z2155,Z2155⟩,⟨(R Z3012 u124 124),Z7159,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4594 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),Z5463,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2351,Z6264,Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z7753 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z593,(R Z4796 u86 86),Z593,Z593⟩,⟨(R u94 Z1530 94),(R (R Z5802 u38 38) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2534 113),Z6587,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u79 Z754 79),(R Z4951 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,Z5955,Z1886,Z1886⟩,⟨Z2790,Z6778,Z2790,Z2790⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z5036,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z5999,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R Z6914 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4264 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1139 24),(R Z5365 u86 86),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2182,Z6159,Z2182,Z2182⟩,⟨Z3086,(R (R Z7220 u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z459,Z4638,Z459,Z459⟩,⟨Z1388,(R (R Z5589 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2390,Z6416,Z2390,Z2390⟩,Z3264⟩,⟨⟨(R u79 Z657 79),(R Z4857 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1645 94),Z5823,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2572 113),(R Z6632 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5082 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,Z6027,Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7038 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4312 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R Z5391 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6198 u82 82),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3162 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z508 u90 90),Z4712,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5702,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6484,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u94 Z711 94),Z4885,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1737 u38 38),Z5846,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,Z6691,Z2647,Z2647⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5164 u38 38) u102 102),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2133,Z6071,Z2133,Z2133⟩,⟨Z2961,Z7104,Z2961,Z2961⟩⟩,⟨⟨Z349,Z4484,Z349,Z349⟩,⟨Z1254,(R Z5412 u86 86),Z1254,Z1254⟩,⟨Z2329,(R Z6227 u82 82),Z2329,Z2329⟩,⟨(R u94 Z3212 94),Z7485,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4763,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1468 u30 30),Z5751,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2518 49),Z6560,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3420⟩,⟨⟨(R u79 Z742 79),Z4914,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1847 100),(R Z5886 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2738 113),Z6747,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4116 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1072 u86 86),(R Z5340 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2164 108),Z6112,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7172,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4602 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),(R (R Z5476 u38 38) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2358,Z6284,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7765,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,Z4801,Z602,Z602⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5806 u38 38) u102 102),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩,⟨⟨(R u15 Z760 15),(R Z4989 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5962 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6817,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5043,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),Z6007,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,Z6930,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R Z5370 u86 86),Z1174,Z1174⟩,⟨Z2204,Z6168,Z2204,Z2204⟩,⟨(R Z3095 u44 44),(R Z7230 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z472,Z4664,Z472,Z472⟩,⟨Z1393,(R (R Z5620 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2397,Z6428,Z2397,Z2397⟩,(R u63 Z3268 63)⟩,⟨⟨Z669,(R (R Z4871 u38 38) u102 102),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5828,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6644 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5086 u86 86) u124 124),Z969,Z969⟩,⟨Z2104,Z6032,Z2104,Z2104⟩,⟨(R u49 Z2926 49),(R Z7047 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4354,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R Z5397 u86 86),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R u108 Z2281 108),(R Z6203 u82 82),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3166 127),(R Z7290 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R Z4724 u124 124),Z512,Z512⟩,⟨(R u26 (R u20 Z1409 20) 26),(R (R Z5720 u38 38) u102 102),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R Z2475 u44 44),Z6492,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3320⟩,⟨⟨(R u94 Z717 94),Z4890,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1782,(R Z5850 u124 124),Z1782,Z1782⟩,⟨(R u100 Z2685 100),Z6700,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4060 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z987 20) 24),Z5187,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z2141,Z6080,Z2141,Z2141⟩,⟨Z2977,Z7117,Z2977,Z2977⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4518 u38 38) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1277,(R Z5416 u86 86),Z1277,Z1277⟩,⟨Z2339,(R Z6232 u82 82),Z2339,Z2339⟩,⟨(R u94 Z3218 94),Z7622,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z576,(R Z4787 u86 86),Z576,Z576⟩,⟨(R u94 Z1479 94),(R (R Z5792 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3436⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1854 100),Z5930,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,(R Z6752 u82 82),Z2753,Z2753⟩,Z3737⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4144,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1079 24),(R Z5346 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2170,Z6132,Z2170,Z2170⟩,⟨(R u63 Z3024 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4607 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5480 u38 38) u102 102),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2367,Z6304,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7786,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4806,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1553,(R (R Z5810 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2543 49),(R Z6604 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨(R u15 Z764 15),(R Z5010 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),Z5972,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6870,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3811,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R (R Z5025 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6899,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4176,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1088 24),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2175 108),Z6140,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3057 127),(R Z7190 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5493,Z1366,Z1366⟩,⟨Z2375,Z6336,Z2375,Z2375⟩,⟨(R u127 Z3257 127),Z7814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4811 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5815 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6618,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5054 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2038,Z6018,Z2038,Z2038⟩,⟨Z2880,(R Z6975 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R Z270 u38 38),(R Z4298 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1181,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1181,Z1181⟩,⟨(R u108 Z2223 108),(R Z6182 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R Z7237 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z481,Z4692,Z481,Z481⟩,⟨(R u26 Z1398 26),Z5647,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6446,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨Z689,Z4876,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5835 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6660,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z975 20) 24),(R (R Z5139 u38 38) u102 102),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2110,Z6044,Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z7065,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4440,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z5402 u86 86),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2301,(R Z6212 u82 82),Z2301,Z2301⟩,⟨Z3194,(R Z7380 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4742 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),Z5729,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u108 Z2492 108),(R Z6544 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3352⟩,⟨⟨(R u15 Z729 15),(R Z4899 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1788 u36 36),Z5863,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2712 49),Z6708,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z5319 u86 86),Z1025,Z1025⟩,⟨Z2146,Z6095,Z2146,Z2146⟩,⟨Z2986,Z7146,Z2986,Z2986⟩⟩,⟨⟨Z375,(R (R Z4590 u38 38) u102 102),Z375,Z375⟩,⟨(R Z1286 u90 90),Z5458,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨Z3224,Z7740,Z3224,Z3224⟩⟩,⟨⟨(R Z589 u44 44),(R Z4793 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,(R (R Z5798 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6579,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u79 Z751 79),(R Z4948 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5946,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2778 u38 38),Z6767,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z5030,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,Z5995,Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R Z6904 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4254 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R Z5361 u86 86) u124 124),Z1129,Z1129⟩,⟨Z2179,Z6148,Z2179,Z2179⟩,⟨(R Z3068 u124 124),(R Z7200 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4632,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z5503,Z1376,Z1376⟩,⟨Z2384,Z6404,Z2384,Z2384⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z647 79),Z4842,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,Z5820,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6624,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5077 u86 86),Z935,Z935⟩,⟨(R (R Z2051 u36 36) u38 38),Z6023,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),Z7034,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4306 u86 86) u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R u108 Z2269 108),(R Z6194 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3152 127),(R Z7255 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z498,(R Z4704 u124 124),Z498,Z498⟩,⟨(R u20 Z1402 20),(R (R Z5674 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6464,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z696 u30 30),Z4880,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5843,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),Z6668,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4016 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z980 20),(R (R Z5160 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2122,Z6063,Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4468,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1239 26),(R Z5408 u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2313,(R Z6223 u82 82),Z2313,Z2313⟩,⟨(R Z3203 u30 30),Z7432,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z545 79),Z4753,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1445 u84 84) u124 124),Z5744,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u49 Z2514 49),Z6556,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3380⟩,⟨⟨(R u15 Z734 15),(R Z4905 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,Z5870,Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z6731 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4108,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1063,(R Z5324 u86 86),Z1063,Z1063⟩,⟨Z2156,(R Z6104 u82 82),Z2156,Z2156⟩,⟨(R (R Z3013 u90 90) u124 124),Z7162,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4596 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1296 26),(R (R Z5473 u38 38) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2352,(R Z6268 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7755,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z594,(R (R Z4797 u86 86) u124 124),Z594,Z594⟩,⟨(R u94 Z1536 94),(R (R Z5803 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2535 113),Z6588,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨(R u79 Z755 79),(R (R Z4957 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1891,Z5958,Z1891,Z1891⟩,⟨(R Z2800 u102 102),Z6791,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z5037,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨Z2855,(R Z6915 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),(R Z4268 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5366 u86 86),Z1167,Z1167⟩,⟨Z2187,Z6160,Z2187,Z2187⟩,⟨(R Z3092 u44 44),(R Z7224 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u26 Z462 26),Z4648,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1389,(R Z5606 u124 124),Z1389,Z1389⟩,⟨Z2393,Z6418,Z2393,Z2393⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z4868 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z5824,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),(R Z6638 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R Z5083 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2084,Z6028,Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7041 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4334 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R Z5393 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 Z2275 108),(R Z6199 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3163 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4714 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1406 26),(R (R Z5717 u38 38) u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2454,Z6487,Z2454,Z2454⟩,Z3317⟩,⟨⟨(R u94 Z714 94),Z4886,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1753 100),Z5847,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u20 Z2665 20),Z6692,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z984 20),Z5166,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2134,Z6072,Z2134,Z2134⟩,⟨Z2965,Z7105,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4496,Z353,Z353⟩,⟨Z1261,(R (R Z5413 u86 86) u124 124),Z1261,Z1261⟩,⟨Z2330,(R Z6228 u82 82),Z2330,Z2330⟩,⟨Z3215,Z7577,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4765,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R (R Z5789 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2520 49),Z6563,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3432⟩,⟨⟨(R u79 Z743 79),(R Z4937 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1848 100),Z5890,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),(R Z6748 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3724⟩⟩,⟨⟨⟨Z178,Z4120,Z178,Z178⟩,⟨(R Z1074 u86 86),(R Z5341 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2165 108),Z6120,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,(R Z7173 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4604 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R (R Z5477 u38 38) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2360,Z6288,Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z7768,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4802,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5807 u38 38) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3559⟩,⟨⟨(R u15 Z761 15),(R (R Z4993 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5963 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6822 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5047,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),Z6008,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2872 24),Z6934,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4286 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R Z5371 u86 86) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6170 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z7231 u82 82) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4668 u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1394,(R (R Z5621 u38 38) u102 102),Z1394,Z1394⟩,⟨(R Z2398 u102 102),Z6436,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,(R (R Z4872 u38 38) u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5829,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6648 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5087 u86 86),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2105,(R Z6034 u82 82),Z2105,Z2105⟩,⟨(R u49 Z2929 49),(R Z7049 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4366,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1196 24),(R Z5398 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6204 u82 82),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3175,(R Z7291 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),(R Z4732 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1410 26),(R (R Z5721 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2476 u44 44),Z6535,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3321⟩,⟨⟨Z719,Z4891,Z719,Z719⟩,⟨Z1783,Z5851,Z1783,Z1783⟩,⟨(R (R Z2695 u84 84) u124 124),Z6703,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z988 20) 24),(R Z5314 u86 86),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨Z2142,Z6087,Z2142,Z2142⟩,⟨(R u26 Z2978 26),Z7131,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z366,(R (R Z4520 u38 38) u102 102),Z366,Z366⟩,⟨Z1280,(R (R Z5417 u86 86) u124 124),Z1280,Z1280⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨Z3220,Z7631,Z3220,Z3220⟩⟩,⟨⟨Z579,(R Z4788 u86 86),Z579,Z579⟩,⟨(R u94 Z1480 94),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437⟩,⟨⟨(R u79 Z747 79),(R Z4944 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5938,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2762,(R (R Z6757 u82 82) u104 104),Z2762,Z2762⟩,Z3739⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4154 u38 38) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1080 24),(R Z5348 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2171,Z6135,Z2171,Z2171⟩,⟨(R u63 Z3025 63),(R Z7185 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4608 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5488,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R Z2369 u38 38),Z6311,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),Z7793,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4807,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5811 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6607,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3574⟩,⟨⟨(R u15 Z765 15),(R (R Z5021 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),Z5978,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6881,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24131 ok24131)
