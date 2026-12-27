import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 112161863598126) (lf 4362346513) (lf 4362346513)) (node (lf 102157552558725185994768402) (lf 14966636582) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 134152364916786) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 9663873040) (lf 2885787659) (lf 2885787659)) (node (lf 1974465) (lf 123159664394326) (lf 1974465) (lf 1974465)) (node (lf 123709622509769) (lf 1099008066416705644) (lf 123709622509769) (lf 123709622509769)) (lf 16846250171)) (node (node (lf 10805715085) (lf 15033171992) (lf 10805715085) (lf 10805715085)) (node (lf 8120705079) (lf 8855419039062914973748) (lf 8120705079) (lf 8120705079)) (node (lf 141302345474265) (lf 9395732492) (lf 141302345474265) (lf 141302345474265)) (lf 3178765)) (node (node (lf 3959644179) (lf 98966515908636) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 8265123241897275113548) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 134148203708452) (lf 16846266603) (lf 16846266603)) (lf 3293511))) (node (node (node (lf 729663413244969092) (lf 3359103) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1466531) (lf 123157382692916) (lf 1466531) (lf 1466531)) (node (lf 64327672078421) (lf 945860937054306354) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114357) (lf 129749620686908) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944059559947) (lf 105562780467216) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213598867) (lf 819750795330633774) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 891787497707962376) (lf 138003542139083) (lf 138003542139083)) (lf 1056887)) (node (node (lf 14161436819) (lf 981883680853491736) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 963870381587464246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 891794094777729044) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 33537319477269) (lf 7084360458003596869660) (lf 33537319477269) (lf 33537319477269)) (node (lf 118760746303624) (lf 9150666047623862812768) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175177963) (lf 93469628776486) (lf 16175177963) (lf 16175177963)) (lf 3277139))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1543577607) (lf 1543577607)) (node (lf 1368201) (lf 131953878499386) (lf 1368201) (lf 1368201)) (node (lf 119311441649815) (lf 1099000917913403462) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 120959835799626) (lf 16577880279) (lf 16577880279))) (node (node (lf 7526974222789667537028) (lf 8855247882485865283600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094074917) (lf 8264961099116549947444) (lf 4094074917) (lf 4094074917)) (node (lf 53332555767837) (lf 7453376393276635529224) (lf 53332555767837) (lf 53332555767837)) (lf 2023647)) (node (node (lf 99516339626117) (lf 1008908577555300376) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581247) (lf 8855355995265201438784) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 7748542319452104507412) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 8043645193033766928412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173398212746) (lf 1098983321566609416) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 972868785957175334) (lf 16040943823) (lf 16040943823)) (lf 3490139))) (node (node (node (lf 40133315338247) (lf 688195) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049810471) (lf 136352864600136) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426882121) (lf 852063) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956283609) (lf 134154915053656) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 85767544340504) (lf 11745222795) (lf 11745222795)) (node (lf 3691405351) (lf 900818887158333492) (lf 3691405351) (lf 3691405351)) (node (lf 1008927827197264028) (lf 1062924286098735112) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 17249018081)) (node (node (lf 14429642887) (lf 1008918473160097816) (lf 14429642887) (lf 14429642887)) (node (lf 13691846788) (lf 9150666030031676768320) (lf 13691846788) (lf 13691846788)) (node (lf 66528037642343) (lf 11140382756) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 1269903) (lf 8265069172313467502620) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 122605479100436) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 11945869362) (lf 140753663541484) (lf 140753663541484)) (lf 3309923)))) (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 123156980039726) (lf 12953329821) (lf 12953329821)) (node (lf 120410953375891) (lf 1062972118746890278) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159701) (lf 13288128572) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 79170474541072) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 131956025983066) (lf 32439284441139) (lf 32439284441139)) (node (lf 1117015867454570696) (lf 7453115184498247565320) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16846266589)) (node (node (lf 3422724115) (lf 819750793317302296) (lf 3422724115) (lf 3422724115)) (node (lf 8120606745) (lf 7379562420672666271798) (lf 8120606745) (lf 8120606745)) (node (lf 9445746397716005191840) (lf 7969885229540465754124) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326221)) (node (node (lf 10537361547) (lf 109961632350236) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575462789254) (lf 1117005965339295822) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943787) (lf 13556596772) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 109963377180726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12544308438262711230546) (lf 1098983324385181746) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 115462009143366) (lf 2023543) (lf 2023543))) (node (node (lf 42333143932933) (lf 9664364560) (lf 42333143932933) (lf 42333143932933)) (node (lf 8929061900174174208146) (lf 864786791604420654) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191345281055680184474) (lf 1062924286098178056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974959)) (node (node (lf 29139004465171) (lf 864791188308672536) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126004372998078618) (lf 9150666024534118629430) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 81370840072212) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 51131384569869) (lf 8264952078723155656732) (lf 51131384569869) (lf 51131384569869)) (node (lf 99739700883462732043010058) (lf 105012487553032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057823949) (lf 891803990382575654) (lf 132507057823949) (lf 132507057823949)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 113262583201856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8191327264458147414166) (lf 1004421477716131914) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 945866979402203210) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095555379332) (lf 8265006115321614434320) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852171301) (lf 8043618184630142189620) (lf 7852171301) (lf 7852171301)) (node (lf 105180088500219139439820828) (lf 8707754990291166740488) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 9445859000902036996286)) (node (node (lf 810733704834072708) (lf 105558753935384) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 8855365002464456196160) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 118757188632596) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 990879889489035404) (lf 7600959364060951412764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59928551710733) (lf 860280996711710732) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 11408998442) (lf 16040714415) (lf 16040714415)) (lf 3342685))) (node (node (node (lf 9740205138888510980100) (lf 16107462768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 15838576735) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708437720) (lf 15838576744) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13892968591) (lf 1116978477548142616) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 7896125296833490157620) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 7969660049559096819724) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 1677910025) (lf 1117005965339246616) (lf 1677910025) (lf 1677910025)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 97860561813540) (lf 66528037642313) (lf 66528037642313)) (lf 3326269)) (node (node (lf 1564823) (lf 1008892084881096732) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339913230) (lf 14966489108) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 1098976173398392882) (lf 7986896979) (lf 7986896979)) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 15101075617) (lf 102266661453876) (lf 15101075617) (lf 15101075617)) (node (lf 133055269986450) (lf 12819185706) (lf 133055269986450) (lf 133055269986450)) (node (lf 13724918087124272185396) (lf 14496235580) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 136355548954736) (lf 102816619602099) (lf 102816619602099)) (node (lf 1117015867454570696) (lf 8707493781512778776584) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16443613405)) (node (node (lf 10134659219) (lf 1116988373152940056) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058061565976) (lf 7896071254737473241142) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 876645) (lf 118756651761676) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 14698111123) (lf 117658213859356) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964745) (lf 1117010363385823316) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 852004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 100066497314840) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 123157516910646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48934106587207) (lf 13289119814) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 129755660517446) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720907) (lf 136349106503696) (lf 86321394720907) (lf 86321394720907)) (node (lf 3557187621) (lf 8043708253324154880046) (lf 3557187621) (lf 3557187621)) (node (lf 1810525) (lf 7969759126551875895304) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 46732801187861) (lf 100061195714584) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 9150566947541339553850) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 7969795161945964691476) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 86322065875085) (lf 9150404801462079504412) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 909832137216704520) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1062940778772791334) (lf 1957999) (lf 1957999)) (lf 3473751))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 123158187999296) (lf 129204361715851) (lf 129204361715851)) (node (lf 1777753) (lf 14966997074) (lf 1777753) (lf 1777753)) (node (lf 70926621122665) (lf 118761349382226) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3154255887) (lf 10469212184) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 864790090139303988) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890977949) (lf 8707773004689676255240) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 1677910023) (lf 1080969471201902616) (lf 1677910023) (lf 1677910023)) (node (lf 581699) (lf 1080969471202066496) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 134150351650836) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 188431) (lf 918820091528314908) (lf 188431) (lf 188431)) (node (lf 13758980237) (lf 909832137485139980) (lf 13758980237) (lf 13758980237)) (node (lf 70926084186217) (lf 7969903260431649685546) (lf 70926084186217) (lf 70926084186217)) (lf 3440993))) (node (node (node (lf 9731907719) (lf 1116992774085738550) (lf 9731907719) (lf 9731907719)) (node (lf 16040452263) (lf 13825114190) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 1004421478253002834) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255332411) (lf 9002984000946279481426) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224988445433233416) (lf 12482723864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 927840484922605620) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827031) (lf 9395535884) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 2214797321) (lf 136347495596056) (lf 2214797321) (lf 2214797321)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 990889780730806308) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473729)) (node (node (lf 1318945) (lf 8265105201110486532124) (lf 1318945) (lf 1318945)) (node (lf 999912930287337614) (lf 111063492804644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 111062620389426) (lf 7718199347) (lf 7718199347)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 113261777895476) (lf 352291) (lf 352291)) (node (lf 48933972369429) (lf 122607492366386) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114419) (lf 16375513148) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 95667175669776) (lf 13624369291) (lf 13624369291)) (node (lf 133603213615283) (lf 8043591159733843034158) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 81372987424776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140754267504860)) (node (node (lf 12013723795) (lf 918833285130780696) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487963) (lf 9150449851752004452406) (lf 33539064487963) (lf 33539064487963)) (node (lf 942187) (lf 134149814779916) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 14564270279) (lf 8265123247394833252438) (lf 14564270279) (lf 14564270279)) (node (lf 13429734148749317144652) (lf 1062968266563715108) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539279))) (node (node (node (lf 1155205) (lf 136350381572120) (lf 1155205) (lf 1155205)) (node (lf 12282290311) (lf 112162668904506) (lf 12282290311) (lf 12282290311)) (node (lf 119311441748167) (lf 1004421477447696454) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 1062958370959196230) (lf 16712130803) (lf 16712130803))) (node (node (lf 112709673787525) (lf 7600869285471334072336) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834773) (lf 7527091336166825705524) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294605) (lf 801715507442368520) (lf 51133398294605) (lf 51133398294605)) (lf 2056431)) (node (node (lf 83418980840614172431630340) (lf 864793387331960856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532543) (lf 9150485886046581620800) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 7748524305053594992660) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 121506840682645) (lf 7527136358968959959068) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173398221003) (lf 105012488110088) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175194347) (lf 111061815083046) (lf 16175194347) (lf 16175194347)) (lf 3277145))) (node (node (node (lf 13356032135) (lf 13690830915) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 13422461000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106603545) (lf 14765514844) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658034793) (lf 134154512400466) (lf 8658034793) (lf 8658034793))) (node (node (lf 9731956875) (lf 837755296490422296) (lf 9731956875) (lf 9731956875)) (node (lf 134152566751380) (lf 8855301945472603127860) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101305037) (lf 9127657480) (lf 15101305037) (lf 15101305037)) (lf 2105585)) (node (node (lf 5838921751) (lf 1008916274136809496) (lf 5838921751) (lf 5838921751)) (node (lf 13758963845) (lf 8265123235300205346880) (lf 13758963845) (lf 13758963845)) (node (lf 16577781959) (lf 8707836061681529323540) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 1319055) (lf 9150503880653881835548) (lf 1319055) (lf 1319055)) (node (lf 14832738445) (lf 14966423564) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200723048) (lf 129753781469226) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539297))) (node (node (node (lf 13490069641) (lf 918844286085726280) (lf 13490069641) (lf 13490069641)) (node (lf 1581231) (lf 14630469716) (lf 1581231) (lf 1581231)) (node (lf 66526426767385) (lf 1062972122102333528) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056411) (lf 1062968266563846232) (lf 2056411) (lf 2056411))) (node (node (lf 9731956877) (lf 13825064984) (lf 9731956877) (lf 9731956877)) (node (lf 4362526773) (lf 981883680853753908) (lf 4362526773) (lf 4362526773)) (node (lf 12986944728738600517664) (lf 91268860657676) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211529)) (node (node (lf 1946378259) (lf 1080987063388209176) (lf 1946378259) (lf 1946378259)) (node (lf 127007486189767) (lf 963882476215369804) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 491556) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 6509830173) (lf 98967723868206) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 129757338239012) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 118759201898546) (lf 16443662547) (lf 16443662547)) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 113261375242286) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 1004418176765280294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 8117540267814424346674) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 810727101253746704) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 131955757547606) (lf 1974417) (lf 1974417)) (node (lf 136904298930391) (lf 5460866824533992112136) (lf 136904298930391) (lf 136904298930391)) (lf 16846119099)) (node (node (lf 10805715081) (lf 16107044888) (lf 10805715081) (lf 10805715081)) (node (lf 8120623129) (lf 8855446060660679245876) (lf 8120623129) (lf 8120623129)) (node (lf 123709890961569) (lf 972854491232043020) (lf 123709890961569) (lf 123709890961569)) (lf 3195149)) (node (node (lf 3959644171) (lf 100066027552796) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575865450695) (lf 9150666036628746534988) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906726091) (lf 13288128548) (lf 15906726091) (lf 15906726091)) (lf 3342663))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 1315079680977813508) (lf 131953475846196) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 51133264076821) (lf 105015306682418) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205941) (lf 134148204068924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42332338626571) (lf 109960827043856) (lf 42332338626571) (lf 42332338626571)) (node (lf 6863008549520194945170) (lf 8264961095818015064110) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733373595) (lf 9127100424) (lf 121510733373595) (lf 121510733373595)) (lf 1056879)) (node (node (lf 7748434236364146507923) (lf 1008905279020367896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1008906378532257846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 909808493555646484) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 33537050976269) (lf 7379508363183486566428) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 1826879) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 7969759143044550311974) (lf 132507057873101) (lf 132507057873101)) (lf 3293523))) (node (node (node (lf 2617319431) (lf 1008895937198424092) (lf 2617319431) (lf 2617319431)) (node (lf 1360008) (lf 136351925076026) (lf 1360008) (lf 1360008)) (node (lf 118211661586583) (lf 13557555274) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 13556842570) (lf 16577880247) (lf 16577880247))) (node (node (lf 918813498284261508) (lf 7084369458605781860368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094074901) (lf 8855256909476329340980) (lf 4094074901) (lf 4094074901)) (node (lf 53332555702301) (lf 108860778528776) (lf 53332555702301) (lf 53332555702301)) (lf 2023615)) (node (node (lf 85771907383428) (lf 900825483422728216) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564859) (lf 9150503900445091135552) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 7969903248337021779988) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 990879889489084564) (lf 8265006121918684200988) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679437) (lf 860268902083624972) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 8707836071577133973542) (lf 16040943791) (lf 16040943791)) (lf 3178845))) (node (node (node (lf 13745036271621) (lf 14362632278) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594852390) (lf 113263388508236) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106505241) (lf 1826920) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058410315284696) (lf 14764802140) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892706443) (lf 981870486713761816) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 8265042163909842763828) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1098953083654569992) (lf 1826911) (lf 1826911)) (lf 17249018049)) (node (node (lf 14429905047) (lf 1117004865827602456) (lf 14429905047) (lf 14429905047)) (node (lf 125358017413252) (lf 918844280784126024) (lf 125358017413252) (lf 125358017413252)) (node (lf 62129454243913) (lf 972868784883023908) (lf 62129454243913) (lf 62129454243913)) (lf 3391803)) (node (node (lf 1564827) (lf 9150512887853136592924) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 909832138022010900) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 972875381952970802) (lf 1990771) (lf 1990771)) (lf 3342691)))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 131953073193006) (lf 15100813469) (lf 15100813469)) (node (lf 133605092909203) (lf 1099000915765919782) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 108858631045180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9597722763) (lf 1008885487810838544) (lf 9597722763) (lf 9597722763)) (node (lf 63225878454323) (lf 136354072559706) (lf 63225878454323) (lf 63225878454323)) (node (lf 123159866687688) (lf 76974940848136) (lf 123159866687688) (lf 123159866687688)) (lf 17248985325)) (node (node (lf 5570207763) (lf 864786790262095896) (lf 5570207763) (lf 5570207763)) (node (lf 8120705049) (lf 7527136373262611120182) (lf 8120705049) (lf 8120705049)) (node (lf 1153045214564941984) (lf 8707754992490189996044) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377)) (node (node (lf 12550643867) (lf 112160655638556) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442438) (lf 8265123242996786741326) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250187) (lf 14093533220) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 1335363) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 112162400469046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 102762974726248130400632852) (lf 778300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147507) (lf 118760544075846) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887580933094851559428) (lf 119856431841296) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 8855301942174068244526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 747672311913824264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138689183988937637950)) (node (node (lf 29139004497941) (lf 900819985864507416) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998013082) (lf 864793388674187322) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 1062930883167944724) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 85837127537679366701088780) (lf 8855247889082935050268) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291179273090748661770) (lf 860280996443275272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 11140562982) (lf 16175177933) (lf 16175177933)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 12885590080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798002144061571222) (lf 1062960575552520266) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 9002983996548232970314) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 9150449830861283524624) (lf 1171471) (lf 1171471)) (node (lf 7852171285) (lf 7379562419573154644020) (lf 7852171285) (lf 7852171285)) (node (lf 12839366271999406604316) (lf 111059801817096) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8658034801)) (node (node (lf 98966516703364) (lf 963875879145439256) (lf 98966516703364) (lf 98966516703364)) (node (lf 11806492703664705601568) (lf 9150512907644345892928) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 120956211920916) (lf 7986815079) (lf 7986815079)) (lf 3195179)) (node (node (lf 270359) (lf 900805693018800156) (lf 270359) (lf 270359)) (node (lf 59929625468941) (lf 860285394758287372) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 108863060230186) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 16644333688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 123158993305676) (lf 11745452175) (lf 11745452175)) (node (lf 53332287332377) (lf 15839518828) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754200477912) (lf 16375513192) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1187857) (lf 11677319192) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 8043699249423435006004) (lf 135801968418967) (lf 135801968418967)) (node (lf 778319) (lf 666609717644263436) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 1677893641) (lf 117653516222488) (lf 1677893641) (lf 1677893641)) (node (lf 47834058006599) (lf 963880277192114248) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 909824986230177828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 1826967) (lf 1080949679992766492) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 105015306240036) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 7453376416366379712562) (lf 7986896947) (lf 7986896947)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 105565196386356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133055538421906) (lf 14966669354) (lf 133055538421906) (lf 133055538421906)) (node (lf 112434528969722038816768052) (lf 14764703804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476787339) (lf 6641530507245635469328) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 7527082325669036064814) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354476007624) (lf 666607514057605128) (lf 136354476007624) (lf 136354476007624)) (lf 1153058959936815324)) (node (node (lf 10403094675) (lf 819754091852234776) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732654616) (lf 8043645207327418089526) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 942181) (lf 120955675049996) (lf 942181) (lf 942181)) (lf 3490065)) (node (node (lf 12550627467) (lf 119857237147676) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 1008926169741606996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 15838576676) (lf 1941613) (lf 1941613)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 105564055535640) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 131953610063926) (lf 12282355879) (lf 12282355879)) (node (lf 47834326425623) (lf 13288333382) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896983) (lf 134153707094086) (lf 7986896983) (lf 7986896983))) (node (node (lf 112709673787531) (lf 7084360451406527102992) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187605) (lf 1116988373153251374) (lf 3557187605) (lf 3557187605)) (node (lf 53332555817045) (lf 765686710423339016) (lf 53332555817045) (lf 53332555817045)) (lf 2105567)) (node (node (lf 83417800140907063963435012) (lf 1008906378532012056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738221977629) (lf 9150666026733141884986) (lf 35738221977629) (lf 35738221977629)) (node (lf 1089999768121016482) (lf 9932603412) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3522847)) (node (node (lf 121506572230805) (lf 7084387479601361141788) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 12818907144) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 108862791794726) (lf 7584211023) (lf 7584211023)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 13422362691) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 131954281152576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287348821) (lf 14497079384) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 120960372670546) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301739535) (lf 783712100156669976) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 7896071253637961613364) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832853197) (lf 115457848393736) (lf 14832853197) (lf 14832853197)) (lf 8657969217)) (node (node (lf 3691192343) (lf 1116998268757737496) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 1116998268757901376) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 7969939277134040809492) (lf 6912794663) (lf 6912794663)) (lf 3457327)) (node (node (lf 86441664369572614215221262) (lf 7896125283639350624284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130306960629963) (lf 9395757068) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132323242088) (lf 118758665027626) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473761))) (node (node (node (lf 13490004103) (lf 864793393975787578) (lf 13490004103) (lf 13490004103)) (node (lf 96218744414351) (lf 131955220676686) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769417) (lf 1062972121699680338) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 990907373722501202) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 12885426200) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1107989974220161174) (lf 8043708256622689763380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 972854491231846412) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 5972893705) (lf 1008923970718318616) (lf 5972893705) (lf 5972893705)) (node (lf 98531217821732469624815622) (lf 9150548940839411433544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 97863514603556) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506497)) (node (node (lf 2214830105) (lf 8265123215508996046876) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998050958) (lf 1564708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111830139851395719213236274) (lf 7969903264829696196658) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 12080283700) (lf 417827) (lf 417827)) (node (lf 64327672045651) (lf 891817741525762098) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 972892974139195452) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624500363) (lf 98965710602256) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 8264952088618760306734) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 666607518621007880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 137455329968348)) (node (node (lf 14161207443) (lf 927840484519739416) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232307) (lf 8265060179407863906358) (lf 67624059232307) (lf 67624059232307)) (node (lf 942115) (lf 945832894541742092) (lf 942115) (lf 942115)) (lf 3293461)) (node (node (lf 15944730714125) (lf 6641611578635998052380) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512009) (lf 9150566962934502342742) (lf 13490512009) (lf 13490512009)) (node (lf 1639371844329750604) (lf 1098997064119549988) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3162451))) (node (node (node (lf 1220741) (lf 10469269532) (lf 1220741) (lf 1220741)) (node (lf 15503646887) (lf 12482936890) (lf 15503646887) (lf 15503646887)) (node (lf 135804250415315) (lf 1004423676470984774) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 1098987168515031110) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 810727103401459728) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 819754093865517108) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294557) (lf 8707664918298619166728) (lf 51133398294557) (lf 51133398294557)) (lf 2056415)) (node (node (lf 83418980840616371454885892) (lf 927843783054671896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516155) (lf 918839882737614912) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 891794097059708948) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 121506840682637) (lf 7600923335263932383260) (lf 121506840682637) (lf 121506840682637)) (node (lf 981897982156300426) (lf 74773770788872) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194343) (lf 118758396592166) (lf 16175194343) (lf 16175194343)) (lf 3293529))) (node (node (node (lf 7305658333200028598407) (lf 13825761358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 117661166649416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348809) (lf 14764728412) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121032793) (lf 120960775323736) (lf 8121032793) (lf 8121032793))) (node (node (lf 9731956871) (lf 864776894657298456) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751380) (lf 9150449850652492824628) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890863261) (lf 129751499767816) (lf 123709890863261) (lf 123709890863261)) (lf 2105569)) (node (node (lf 12282159251) (lf 1117002666804314136) (lf 12282159251) (lf 12282159251)) (node (lf 15369576581) (lf 8855419045659984740416) (lf 15369576581) (lf 15369576581)) (node (lf 16577781927) (lf 990873288862040084) (lf 16577781927) (lf 16577781927)) (lf 3227955)) (node (node (lf 1564833) (lf 927827290783072284) (lf 1564833) (lf 1564833)) (node (lf 15906480269) (lf 1004421473555382284) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200706664) (lf 8707836073776157229098) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3162467))) (node (node (node (lf 900799099506311300) (lf 109956800512035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433745) (lf 15033172052) (lf 1433745) (lf 1433745)) (node (lf 103972048137830297584173128) (lf 1099000919121363032) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056379) (lf 9003074076237361938520) (lf 2056379) (lf 2056379))) (node (node (lf 9731956873) (lf 688152) (lf 9731956873) (lf 9731956873)) (node (lf 3691421721) (lf 1008905279020630068) (lf 3691421721) (lf 3691421721)) (node (lf 106390194929471084095537184) (lf 7969741114352389636108) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3227913)) (node (node (lf 1946378251) (lf 1117015860944044056) (lf 1946378251) (lf 1946378251)) (node (lf 113812943986823) (lf 1008918473160163404) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 118753161871396) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 2214797329) (lf 100067235512366) (lf 2214797329) (lf 2214797329)) (node (lf 50033618231379) (lf 134153237332004) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 120958225186866) (lf 16443662515) (lf 16443662515)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 6510092321) (lf 11677630510) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020455122562727954) (lf 1004421475300212774) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1062947375842918450) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885902347) (lf 819734300642705424) (lf 2885902347) (lf 2885902347)) (node (lf 131954281660560) (lf 136353804124246) (lf 131954281660560) (lf 131954281660560)) (node (lf 136903762043081) (lf 630578717038575624) (lf 136903762043081) (lf 136903762043081)) (lf 16846332141)) (node (node (lf 720655664502898824) (lf 16643981336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362510361) (lf 7084387493895012302902) (lf 4362510361) (lf 4362510361)) (node (lf 1153045214564942040) (lf 108861046964236) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244301)) (node (node (lf 6107389979) (lf 102265050841116) (lf 6107389979) (lf 6107389979)) (node (lf 963883583378350214) (lf 963883575726997582) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906726059) (lf 108858631045156) (lf 15906726059) (lf 15906726059)) (lf 3490121))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 1315106070263537698) (lf 136351522422836) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 64327403610133) (lf 1062954527366152242) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547829) (lf 111063962566726) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559941) (lf 112159850332176) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 9150404811357684154414) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410684874907) (lf 972852292208590856) (lf 120410684874907) (lf 120410684874907)) (lf 1007735)) (node (node (lf 1220629) (lf 1080962874132037656) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8265123229802647207990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 9932406804) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 51129237020685) (lf 7600869292068403839004) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081294923) (lf 1564767) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 801731997163995174) (lf 15906726093) (lf 15906726093)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (node (lf 135804116164759) (lf 13556768842) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 129755928952906) (lf 16577781975) (lf 16577781975))) (node (node (lf 918820095555379338) (lf 9150404794865009737744) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7852236853) (lf 9150404814656219037748) (lf 7852236853) (lf 7852236853)) (node (lf 51132995575837) (lf 8117459179931387346952) (lf 51132995575837) (lf 51132995575837)) (lf 1958111)) (node (node (lf 98966516703378) (lf 918839882200645656) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564855) (lf 927847081992372288) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 909808495569223700) (lf 1941733) (lf 1941733)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 8855301932278463594524) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 59929625469003) (lf 105012755988492) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 1098969576328986662) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 14631067738) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 13690896460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 15838576703) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477940) (lf 129757136912476) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11745222791) (lf 1008892084880637976) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 7600977391653600460852) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 666609713080860684) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 963870385950048390) (lf 1008919572671741976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15302459524) (lf 7896125307828606435400) (lf 15302459524) (lf 15302459524)) (node (lf 66528037642341) (lf 11408850980) (lf 66528037642341) (lf 66528037642341)) (lf 3506491)) (node (node (lf 1826971) (lf 963856087936303132) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 12819005460) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 97863514685490) (lf 7852679251) (lf 7852679251)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 136351119769646) (lf 12953329809) (lf 12953329809)) (node (lf 133055538446547) (lf 860285396771553322) (lf 133055538446547) (lf 133055538446547)) (node (lf 13724918087124272316500) (lf 13556596796) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403029131) (lf 1080943082922508304) (lf 10403029131) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 131956428636256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354476007638) (lf 7969624018563054534664) (lf 136354476007638) (lf 136354476007638)) (lf 17248985309)) (node (node (lf 5570256915) (lf 927837185984806936) (lf 5570256915) (lf 5570256915)) (node (lf 1405158271735988248) (lf 7600923349557583544374) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1153045214564909216) (lf 111060070252556) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408145)) (node (node (lf 14698127515) (lf 113260167282716) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 981902372551442516) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 14496235556) (lf 16846250155) (lf 16846250155)) (lf 3342667))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 113261912113206) (lf 1368103) (lf 1368103)) (node (lf 12544308438262711230484) (lf 134155384815676) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8121147495) (lf 120959567364166) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797105876965343236) (lf 123154966773776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 9150449847353957941294) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 8707610875103090622472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 46731190542357) (lf 918834384642424856) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026805) (lf 8265006138411358617658) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 93468420816916) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 85837127663781805736280084) (lf 7084369465202851627036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233316286277107722) (lf 860285394489851912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676941) (lf 972868784883204134) (lf 15906676941) (lf 15906676941)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 117660629778496) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061472918) (lf 1062972121162809418) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 1062960569982451786) (lf 2039929) (lf 2039929))) (node (node (lf 1140973579) (lf 9150503874056812068880) (lf 1140973579) (lf 1140973579)) (node (lf 33538661720085) (lf 7527136372163099492404) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977997) (lf 7969903241739952013320) (lf 123709890977997) (lf 123709890977997)) (lf 8658034785)) (node (node (lf 1237015) (lf 981890277923356696) (lf 1237015) (lf 1237015)) (node (lf 17248559265) (lf 981890277923520576) (lf 17248559265) (lf 17248559265)) (node (lf 7047274567) (lf 9932963860) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 270351) (lf 8043681221830785957916) (lf 270351) (lf 270351)) (node (lf 14832738507) (lf 891817738975625228) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 8707755008982864412714) (lf 1974385) (lf 1974385)) (lf 3375457))) (node (node (node (lf 9740205143287027277830) (lf 16643981379) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 131955086458956) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 16375513183) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200461528) (lf 134156257230956) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 9346855575561) (lf 12080021528) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 8265060178308352278580) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 8707529812508821061644) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 48929945329673) (lf 119852807913496) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768226848834) (lf 1008916274136907848) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 11945787428) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375425)) (node (node (lf 1564815) (lf 1116978477548601372) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 122607492284452) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 108863597101106) (lf 8255332435) (lf 8255332435)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 109963242962996) (lf 303139) (lf 303139)) (node (lf 51133264076883) (lf 1062954526829281322) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724904574675183108148) (lf 852028) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13624270987) (lf 702640712344371216) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 7600869301964008489006) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 666607515668217864) (lf 1794139) (lf 1794139)) (lf 140754267570412)) (node (node (lf 12013707411) (lf 864790088797028376) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 9396092940) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 14698111115) (lf 123155772080156) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745161) (lf 1117012562409111636) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 16375513124) (lf 62129722712141) (lf 62129722712141)) (lf 3457359))) (node (node (node (lf 1122437) (lf 113254932439064) (lf 1122437) (lf 1122437)) (node (lf 11745419399) (lf 136351656640566) (lf 11745419399) (lf 11745419399)) (node (lf 103367511432038939215151126) (lf 14966898758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 9002956972751445442630) (lf 7986896951) (lf 7986896951))) (node (node (lf 112710479093899) (lf 7379508356586416799760) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852171315) (lf 7084369478396991160372) (lf 7852171315) (lf 7852171315)) (node (lf 53332555817037) (lf 8707628889501600137224) (lf 53332555817037) (lf 53332555817037)) (lf 2105535)) (node (node (lf 83418980732527781374738436) (lf 1080963973643681816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1423171021246464028) (lf 8265042170506912530496) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1876069) (lf 972858889278554132) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 121506572230797) (lf 837755298235498524) (lf 121506572230797) (lf 121506572230797)) (node (lf 113813212455051) (lf 9127583752) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 7969885243834116915238) (lf 7584210991) (lf 7584210991)) (lf 3178841))) (node (node (node (lf 11208417415) (lf 13690830883) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 136352327729216) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48934106603593) (lf 14496292952) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131113) (lf 14093713490) (lf 8121131113) (lf 8121131113))) (node (node (lf 5301723147) (lf 810733698323546136) (lf 5301723147) (lf 5301723147)) (node (lf 12148162708) (lf 8043645206227906461748) (lf 12148162708) (lf 12148162708)) (node (lf 121510733389981) (lf 118756383326216) (lf 121510733389981) (lf 121510733389981)) (lf 8657838145)) (node (node (lf 5838675991) (lf 109956800512024) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 8265105220901695832128) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 8117513229723985657876) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 1319067) (lf 8043699236229295472668) (lf 1319067) (lf 1319067)) (node (lf 121509793849485) (lf 12818939916) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 120957688315946) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490145))) (node (node (node (lf 9731907717) (lf 981886984287633466) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 136353267253326) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287234073) (lf 1098993770618060882) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 9003002015344788996178) (lf 2056435) (lf 2056435))) (node (node (lf 1224996691971784712) (lf 13422362648) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107989974220062870) (lf 8855364995867386429492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 1098955282677268492) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 84628054144109948558278664) (lf 1117010363385823256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 98531217821735768159698950) (lf 9150593976835685220424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1098976173398310948) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 2214830097) (lf 9150566931048665137180) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998018190) (lf 778276) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 909824988243640370) (lf 16577896691) (lf 16577896691)) (lf 3260781)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 117659824472116) (lf 1368227) (lf 1368227)) (node (lf 51132995624981) (lf 909832140035276850) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662517) (lf 118754235842620) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 7084369475098456277038) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 8707529810309797806088) (lf 121510733439179) (lf 121510733439179)) (lf 140753864851676)) (node (node (lf 12013756563) (lf 98961684070424) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 8265069186607118663734) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 8707836057283482812428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326229)) (node (node (lf 33537051025429) (lf 7084333436405832597532) (lf 33537051025429) (lf 33537051025429)) (node (lf 119310502125705) (lf 9150593984532266614870) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639370194860933196) (lf 129749620686884) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3195219))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 119859250413626) (lf 15503515783) (lf 15503515783)) (node (lf 119311441748119) (lf 1062972120894373958) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 115462277578826) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093893) (lf 8043591143241168617488) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412517) (lf 7896026217641687826484) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398229021) (lf 9127297032) (lf 51133398229021) (lf 51133398229021)) (lf 2056383)) (node (node (lf 83418980840616371656237060) (lf 102260219002904) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516151) (lf 8043699256020504772672) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 8707754996888236507156) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 121506572181645) (lf 864776895999770652) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053955576194228362) (lf 1062954524547579912) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175194319) (lf 11140923430) (lf 16175194319) (lf 16175194319)) (lf 3359067))) (node (node (node (lf 1122313) (lf 688163) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 14967079004) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943320) (lf 14496366680) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11745239183) (lf 918820090991050776) (lf 11745239183) (lf 11745239183)) (node (lf 16376045716) (lf 7527172400960118521908) (lf 16376045716) (lf 16376045716)) (node (lf 15101304989) (lf 134149546344456) (lf 15101304989) (lf 15101304989)) (lf 2105537)) (node (node (lf 14429642899) (lf 112155823800344) (lf 14429642899) (lf 14429642899)) (node (lf 15369609349) (lf 8855446067257749012544) (lf 15369609349) (lf 15369609349)) (node (lf 15503777959) (lf 1062930883168501780) (lf 15503777959) (lf 15503777959)) (lf 3211577)) (node (node (lf 1826977) (lf 7896134290838605381660) (lf 1826977) (lf 1826977)) (node (lf 130306960629901) (lf 105012756545548) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194349) (lf 1062942977796407338) (lf 16175194349) (lf 16175194349)) (lf 3228003))) (node (node (node (lf 1138699) (lf 981902377450422358) (lf 1138699) (lf 1138699)) (node (lf 1974447) (lf 16107044948) (lf 1974447) (lf 1974447)) (node (lf 103971162662587912732344344) (lf 134153237332072) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846315739) (lf 1098999263142936668) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520417976457) (lf 14362001432) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120623157) (lf 1080962874132299828) (lf 8120623157) (lf 8120623157)) (node (lf 12987084341976450695200) (lf 801717703512834060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293449)) (node (node (lf 3959660571) (lf 1117024657037197336) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 1117004865827668044) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 6979813412) (lf 7181262891) (lf 7181262891)) (lf 3227975)) (node (node (lf 4362346521) (lf 102266258800686) (lf 4362346521) (lf 4362346521)) (node (lf 63227757748243) (lf 134155384815652) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 11946229810) (lf 16577880275) (lf 16577880275)) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 119858445107246) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 1004423674323501094) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 1098976173398753330) (lf 2007157) (lf 2007157))) (node (node (lf 5033385995) (lf 864770297587499024) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 7305541231908302716936) (lf 136904298930377) (lf 136904298930377)) (lf 16846332125)) (node (node (lf 1204243) (lf 810743593928343576) (lf 1204243) (lf 1204243)) (node (lf 8120705077) (lf 8264979114614571089974) (lf 8120705077) (lf 8120705077)) (node (lf 1013431976714764448) (lf 7748524300655548481548) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293453)) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177416278150) (lf 1008919572671791182) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943819) (lf 1062958370958917668) (lf 16040943819) (lf 16040943819)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 105565330604086) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045589) (lf 1062972119552196658) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498612) (lf 8707773038774536716358) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42333143965709) (lf 113259361976336) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 7600896323561772761134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029675210) (lf 74773770305544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007727)) (node (node (lf 46730922074131) (lf 1116991671687872536) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078634) (lf 9150593966940080570422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 972858889278357524) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 51131384569877) (lf 810733700471226396) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385855918146) (lf 860264503768612872) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175177957) (lf 97867675353126) (lf 16175177957) (lf 16175177957)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 112163071557696) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 14966931530) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 134153975529546) (lf 16577781943) (lf 16577781943))) (node (node (lf 918820095354028164) (lf 864770298930003984) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3557072917) (lf 837768492375031860) (lf 3557072917) (lf 3557072917)) (node (lf 12839366271999406669900) (lf 891787499989942280) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 1958079)) (node (node (lf 98966046916740) (lf 927847081589604376) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564847) (lf 8265069192104676802624) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 115458653700116) (lf 2007269) (lf 2007269)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 9150449837458353291292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132458688525) (lf 1004393985764278284) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 97867943788586) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 15033720928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 117661435084876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332287332425) (lf 15839256684) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315284696) (lf 134155183489116) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892706439) (lf 1080949679992307736) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 918833285667848244) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 81373255860236) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 1677910037) (lf 1080977167783411736) (lf 1677910037) (lf 1677910037)) (node (lf 15302492292) (lf 8043699260418551283784) (lf 15302492292) (lf 15302492292)) (node (lf 62129454227529) (lf 972870983906312228) (lf 62129454227529) (lf 62129454227529)) (lf 3277117)) (node (node (lf 1237135) (lf 981870486714220572) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339945998) (lf 9932890132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1062947375842558002) (lf 7852679219) (lf 7852679219)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 100067638165556) (lf 15100813457) (lf 15100813457)) (node (lf 119861130453138) (lf 909832139498405930) (lf 119861130453138) (lf 119861130453138)) (node (lf 13724918087124272316468) (lf 14093533244) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 1116971880478343184) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 136354475212896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354006221000) (lf 630578721601978376) (lf 136354006221000) (lf 136354006221000)) (lf 17248919773)) (node (node (lf 5570453523) (lf 95663149137944) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058732671028) (lf 864791189650931766) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 843877) (lf 115458116829196) (lf 843877) (lf 843877)) (lf 3440913)) (node (node (lf 12550627475) (lf 10469670940) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745223) (lf 1008923970718318676) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 14764703780) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 1335320) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 119858981978166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 909835989198389318) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 13288407110) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474035109892) (lf 131951059927056) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094074931) (lf 7896134300734210031662) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956382669815962) (lf 93467615510536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 46732801155093) (lf 927841584031383576) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026781) (lf 1008908577555513402) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 97866467393556) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 819740899725983772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 891817738707189768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218402152652) (lf 91266444918822) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 119859653066816) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 14093639762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 1098989367538286666) (lf 8121147497) (lf 8121147497))) (node (node (lf 1140973575) (lf 1008885487811330064) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299813) (lf 7600923348458071916596) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101305051) (lf 909801898499457032) (lf 15101305051) (lf 15101305051)) (lf 8658034753)) (node (node (lf 1677910035) (lf 1008911876090232856) (lf 1677910035) (lf 1677910035)) (node (lf 140750441922720) (lf 1008911876090396736) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274535) (lf 129752305074196) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 221199) (lf 8265042150715703230492) (lf 221199) (lf 221199)) (node (lf 15906480331) (lf 1004411577950584844) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946281) (lf 111062083518506) (lf 62129856946281) (lf 62129856946281)) (lf 3408225))) (node (node (node (lf 9740205143287027277828) (lf 864791194952532022) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745419407) (lf 136353133035596) (lf 11745419407) (lf 11745419407)) (node (lf 48933972287513) (lf 16376389748) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056315) (lf 8117540285406610391122) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 12214255640) (lf 18143082815497) (lf 18143082815497)) (node (lf 855784546461073558) (lf 8855355988668131672116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827035) (lf 801717702841630732) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 5972893717) (lf 123151745450008) (lf 5972893717) (lf 5972893717)) (node (lf 98530627489893313900199942) (lf 1117002666804412488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 972875381952888868) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 8043744272225569259548) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998051014) (lf 14965768228) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 8117459203021131530290) (lf 8255332403) (lf 8255332403)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 112162266251316) (lf 319523) (lf 319523)) (node (lf 64327403610195) (lf 1098983323848310826) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087123332661300) (lf 15838576700) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 11476885643) (lf 8264843985735028801552) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 810743596075876398) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278219) (lf 7305577260705321746440) (lf 51133398278219) (lf 51133398278219)) (lf 140754267570396)) (node (node (lf 14161191059) (lf 900818886352863256) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 8855301946572114755638) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 14698373275) (lf 131951865233436) (lf 14698373275) (lf 14698373275)) (node (lf 12101532535098123534344) (lf 1117015860944044116) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1639371844329750628) (lf 118754235842596) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490127))) (node (node (node (lf 10000375941) (lf 113254932701208) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 103367511432038939215052822) (lf 1004418178912763974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 972886378143219782) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 7527082309176361648144) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834789) (lf 7379517383576880857140) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555816989) (lf 97865662087176) (lf 53332555816989) (lf 53332555816989)) (lf 2056439)) (node (node (lf 83418980840616371656237074) (lf 1116992771199516696) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564735) (lf 8855337980866691924032) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 88521223348365) (lf 9150422815860589019164) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410282221707) (lf 14966390792) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 8707755006783841157158) (lf 7449731119) (lf 7449731119)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 13691543628) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 112163608428616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426882133) (lf 14967046232) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131097) (lf 129756465823826) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301985295) (lf 819740897712504856) (lf 5301985295) (lf 5301985295)) (node (lf 16376045746) (lf 8265006135112823734324) (lf 16376045746) (lf 16376045746)) (node (lf 14832853149) (lf 120955406614536) (lf 14832853149) (lf 14832853149)) (lf 2105593)) (node (node (lf 3691175955) (lf 963880277192015896) (lf 3691175955) (lf 3691175955)) (node (lf 15369609417) (lf 8855401031261475225664) (lf 15369609417) (lf 15369609417)) (node (lf 16040911015) (lf 8117540251321749930004) (lf 16040911015) (lf 16040911015)) (lf 3522863)) (node (node (lf 1319063) (lf 8265060165114212745244) (lf 1319063) (lf 1319063)) (node (lf 15906611405) (lf 9396019212) (lf 15906611405) (lf 15906611405)) (node (lf 1657395039200723052) (lf 11409358890) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 1116998271643877440) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 14362001492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769369) (lf 1099000918718709842) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056427) (lf 9003002018643323879512) (lf 2056427) (lf 2056427))) (node (node (lf 1224996691971768328) (lf 13690830872) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 963869282075836468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695256) (lf 747674507984289804) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3178761)) (node (node (lf 1269787) (lf 1008926169741606936) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 8265069198701746569292) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 108856349261860) (lf 8255283307) (lf 8255283307)) (lf 3547567)) (node (node (lf 4362346525) (lf 8855446047466539712540) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 1826852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 115460666966066) (lf 16846332147) (lf 16846332147)) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 119858847760436) (lf 1400995) (lf 1400995)) (node (lf 64327135158293) (lf 12819251250) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 1098997064119550012) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 102264245534736) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 7600878309163263246382) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 9002677715489687502856) (lf 121510733439131) (lf 121510733439131)) (lf 1056891)) (node (node (lf 14161240211) (lf 963869282075574296) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949019) (lf 9150512902146787754038) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892581) (lf 1098955282677825548) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 33537051025421) (lf 6715425576528734748700) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270217) (lf 9150666044325327929434) (lf 14564270217) (lf 14564270217)) (node (lf 1639371844329701452) (lf 134148204068900) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 3227987))) (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 123157785346106) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804250415303) (lf 1098987173548294214) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 118760812511306) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 8264952072126085890064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 8043600170231632674868) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767885) (lf 972852292208787464) (lf 53332555767885) (lf 53332555767885)) (lf 2023663)) (node (node (lf 99516339626131) (lf 981886979388424216) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 8265060184905422045248) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 111060607123476) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 720662262378037388) (lf 7896071240443822080028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1053962173263995018) (lf 1062972116733624328) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175194287) (lf 129753513033766) (lf 16175194287) (lf 16175194287)) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 1335380) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 131954818023496) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348761) (lf 1564776) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554777) (lf 129756868477016) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 927827290380009496) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 7600959377255090946100) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 8707836055084459556872) (lf 14832738461) (lf 14832738461)) (lf 17249018097)) (node (node (lf 12282159239) (lf 963882476215304216) (lf 12282159239) (lf 12282159239)) (node (lf 15302492360) (lf 9150593972437638709312) (lf 15302492360) (lf 15302492360)) (node (lf 1108016365720617126) (lf 91263491948580) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277113)) (node (node (lf 1269911) (lf 8043708243428550230044) (lf 1269911) (lf 1269911)) (node (lf 1062970472097464460) (lf 122605478903828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248952557) (lf 1098971775352242218) (lf 17248952557) (lf 17248952557)) (lf 3260771))) (node (node (node (lf 1812045835) (lf 702640708586242064) (lf 1812045835) (lf 1812045835)) (node (lf 1581201) (lf 16643981396) (lf 1581201) (lf 1581201)) (node (lf 103972048137830297584074776) (lf 1099008064269221996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16846250203) (lf 1099008059235991656) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731940489) (lf 14630469656) (lf 9731940489) (lf 9731940489)) (node (lf 4362526745) (lf 8265123228703135580212) (lf 4362526745) (lf 4362526745)) (node (lf 12987084341976450662432) (lf 97865930522636) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326217)) (node (node (lf 6107144219) (lf 95667980976156) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 9150548943038434689100) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 129749620326436) (lf 16040960235) (lf 16040960235)) (lf 3260743)) (node (node (lf 6509830169) (lf 105564793733166) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222141603906) (lf 12819152934) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 129754318340146) (lf 16577880243) (lf 16577880243)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p25994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c862be8f209ee714fc7694ee786763b9a771c3511dc53b0e01c8ec29d1f135c7474277868e09da1fbc4f307ed094e10f825284af087c12b4255843e0952253c4ef094d0fc627983f087df13cc1f743f589e60fd2178c34505e10bd61a282f485ef0d1417b432786860c9a192c343064908fe10e823e84b3087c12c42a384420a8a153c221054d113e278844e889b13c4226444b89e2112a177c34505dd0bce1a282f28557088415542a584420a92154c2210551096e10f825a888f13c4223444989e211221a7c341069d14262768508895f13bc25744ab89de12aa254c4ef095112b627784ac8a0f13b4283450589da1412285c4ed0a1533a610f8ce89d7713c475d4ec5868a3b127b8c03b1d313dbe3e8871f90321c7a396c72d03a51ece3eb87b29edb01440f74f6b8e3620422adc55b0cc91f9e2a287e69ed306540a54f6780b215741c54f65844219ec33a82aa81cb039407080209ec73bfc7a74f618daa11ac260812d1e9e3bfc78c4f5f8cf2135c34b4f5d89823d0a78cc1f7065e05f40d641cb8d9a13a47ad83fb0f7a1efc411881f0f9a1eb478c81cb08691ca63ec81ad0eee1ca27a1c2051e853d6e0c2867307f612627acc67b064d13fe27284fe9eaf00d41b24f5588e211a422b89729ea716ec2dc85329ea31f4440bc819102d3d3e27281f9098213ea7a6cb5116ae0fec5ad4f4b84d209527a4c6af0d6e1a4a7a2c6051e89290e52189989e8f13c4322837d08993d1609084109e87139436a84fb1dd60d2a521ca55065e290a7a0c0371d693b0601c8ec086530d0c1944f3f879a0d9a79ec11708253cee27884ed09193ce61558021049a064c1954f3789de13c42064f358ab6155c364428d84360a32545ca8507f62a2a799c11708213cc633d83289dcb1b647724f2f8dba0d3a796c54d008a15bc753c06b0fd61bf63e586fc9d0b1b0c3608e848ea33a9c3a84f2b81a2099a794c20709be3c92195c34306553c9e1a1867b06553c960c581c499d3163c04d825896eb171c2e1853296e30864040824a95b711e45b84ac588ca117c2318b74926f05cc0b58ce8924f24dc4938adb156a0c2c5624adb85fe0c0c56d4927926e249c489830112293c8e35b86ad0cd53c8610c808904953c7e085802f05a2107c75e8f1d8e3204e238dc7cb0e351c763b5871c9e3704c40d64f1988d213ea1f9c4ed01be0fca3eec3410dce08441a7474d8dce142a388c6dd0d3118d610186d109ca16d419f80d1062a1f343e9882310061cac3a888210e22200478b826701e603d42eb85d9048a153c0218081004a15ec29b824b0e9e1d343e588150dea1f743a2800d0a3a08c40ab863503a61aac0bb866f06553c5e2da833f01a2099278ac4e50da213f2789c53d0b39092629f857b0432020476982490e921cd2788cef90dae1b22286c6e70a193c3e13b809501d20ef2786c08904911d6640d87588a1b13b4108850c9e17037c0824f0980a603a41c5429f80423a4414f82f29e0f02441dd4f0590461d42781c1db03da0412780c4e509fa06ac77fc7cf0e47207c3914efd8da213942d983e90bb23bee753878e9df319dc77bc6750a653bd625b8a688193161c2e540c5818a00440644ef3839e03ca778c67909ae1a62777c17f09353aae27980e91d553bb604883be9dd71dcc3eac7d70fa93ba601b8ea300413b9e339818506413b962dc86c8839317d4299863b0c4d071e0e381d503913b5e28e8ed70b3908a629d82289dc7154c02383729dc3089c76fc0691dbb1cdc37cc81d0df13b6e167822a8cdb19ec36446698cda1abc3344ed98fe61ce276bc7ef10361f6a76ac4270c293b4e10a802d04553b462bc85989d9f00c407f80c29d9b15ec2cc47f3902a1fca765c2cf0c293b262ca856c9d8f1cf411346f38de6203c30a4ec58c92058c1794ec38a463b061ec83669d7f107c085813a9d7b1504168822a9d7719240b1844a9d7307e40e984fb0e56208c3e64eb782761c6639d87fb0e311e1e3c3881b0e01052e33c84aa828b052c00981449d6b023c05f459f89da14322cdc59f0a22166a1f2ce4507ca38c2759c579078a1672758c58f01360ef2757c5150ad93ab6047826904ad3a8e089811103dd1d0675187409d5717241f9469d837a1a6e34d86ad0d393a2611082d31d113aa627983f28f031f2c3c04ea790461ff23bcc81b0f0d1bae37587789d4b00940138ce69d47206c3f24ea187b6364a3a4c81b0e911e8637987a09d3f15341b847e787ae0d9a377c6ef0fcd3a762b785170c191dee377877a9d3716743c3881b0fdd1d0e40e87429d33151c1b34149822a052274bc81b0e811d6e3ad88150e993a563e98e9390061c420b0c15d02c20082748c15f02b60082747c679031a12aa746c0d101e90d2e19c834a963301c403a8020926f24dc58c830905fa24a258cc93716320bec4a94937860e0be418289369d1711ac234845312e928f6745832d147a28fc2598a3a9d17292c52784b314a13a2608a85fb054d3a1e0eb81df03893a160d981b903dd3a0e0ec81e10389089e10a82269b030874294829d047d35d66ba8d809bd337a415782c11ad937a66f082b11af136067418d81056237a26bac2c5055e0b046ba4e83856a0b246b44e8180a201540f74ce580723a02642cc851d0600940148ce49d073214649802d19053216013802b005e3212740c3d106cd) (q (ReplayFast.packedGroup 6 0x405a3a6c2110e9939061d28e40a0e3082c284506f841e167a836c203201941ae10184fea0d3055431784348ec71d8c3f147338e7e1cca833d05b00414196748802105260bca831c5b30bad3ba6047821f1dd12b6e32d86571cfd2b162328471171d2566562897b12b211844b94ac5958a2b6c5ce505f951e297423c8900a0af415c4b8846712b5417682f847520b941860b1844ea0bf417c5b9847712ad417e22e845f12b54176239845b12e9416e08f811b03dd416623a846b16dd415e239846912a9415647d84c111a1414e1a1818b03dd406e07385bd203541460c5832aa09f08cc13b504d85fe25ea825c5c901d20fd27cac0e31f2940c615690311ae9412601d8146a08f023c2c282569f1708147c5504583163cc2821c5fb0c4d410674a80f2a00340040794f0189ca117c0aa8f0109fd40fe0218230a07b00cc03d503b87ce40e63ca87d2a06f0a247735031822a0a8a1dbc3b7032a12b27eac3b120611e4e7ea8792a06b1cac3cc503382b218dc77250318d5a1ac425681e11d5140be021854f0e6140b601b80bea05705fc24c4fb983c212b23a7c24b008600343a7412982523ee2378c7890de140a601c87e6a04f00cc7778020a04b00d41b04f9f8cf23e7a811c033028d40860c684d10389407e290852d0c4d40763d787d0a0370dec1fa501984123cba80bc4d90a1540560ea834ea02704b40d54fdb8416136c7ed5011869606bc807c7270ee5403606980f2a0171eac3e684fe8313061c0c48b18a013061c0c48020a00f06340e250059ebe070c801c5f91e654006749872e8f231efc3c84fff83163c9a7fec5470c4d3fee35786b70d313fe62ce87098e121fe27fbc67b0d313fd632086c89fe70e947f8c5b707cd17fe2ff86c89fdf16dc1324fed84123c927f5c56f1fd31bbc39b4fe78bce1f6a7f2c7730faa13fa7f1c58d04b53f8633c84cf0d313f7e374873504553f7606885b51dc13f6e372850a9fb3161412a4fd78a8e0d927eac7af086d3ea636d8fa89fa7019407a47038dde1c0a7e8c2051f0d3dee7bd85d69f6b16d47da4fcf8dde1fc27e6c3a307cd3f2e01c83609f6b1b4c7da4fc98db613647cb471f8e3e1c3a7e3c06508ea03dc7e2ce9509fd3f0e782870a9f8319cc1d2849a9f7f3a4417a4fbd81ae0fa27ddc683095d3ee60bc81ac9f0b16cc7c24fb781a60fa41c985d89f1b0d2c7c680f29f6b3e4440385d69f671ef43904fb1832e12b27d7c1af0e4b1c940794fad830a126a7d5c54506bd3ea610584dd0a153e9e10584db0a153e960c684ac9f4715741c44fa183c204127cfc3b109593e7629f8f9b9ee63e6676c859c9f2f083c2854f95876a02727c9c1970d0612b22edc37707e117562ed86a30ba93e460fb8f8f8da60d2a7c6c7130ee53e2e36a834a9f131f543aa4f878daa0d2c77584fc9f0b034c1f34f839d2603d27c0c8010bb13dfe04880c69dff06bc77f84fc9efb19e425648078eea201a7bdcf4b09fd0e5e1b583969ef30fec24c4f5b89fa3d2e3ea88049dab3b5407a4f398f1e1c2a796c5b704cd1c9674987249e573dd478fce9501e93c363ef87cc9e031bd43e64eef8092012c0f74731801a1cc2772c1d30fc13b8607985d71dab1c544034ecb8b7a0fd275ec7fb0a393ae62de85e09d5b0ddc2264e9f81a603d231ac3430c693a761108f38853f0d1414f482989ca3ae2413c5391d39072e31781ca904b0e4c796482383f23c02410c0291dc1207e29e8ed4903b1504765481b89ce3d6a40cc6771dc9205610e8f4a901f0cfc795474d89da1d32404c2151e3d200e2be8f0c8faf139c77747cb86a23a7a3e0c02f1d7908a610a82288eef087c7564223842a088a132c33f04c9092e10c824a875f0d4c1d744fd89ca13f21b6c35106d90dce1a883728463085c118422f842e08ba133c33f04cd0eae1a983aa84c70cfc1314225842a0892115c21504550a3e10d828e88070d54201436f86a20dba1b8c35106e10dd61a8837487ff0d541ff440786aa101a200c3550801126e273849a87cf13ac1f3472b8eee1caa3bac7770ee91d5e3bb87568e2b1ddc38a41d38fae074a393c7d70e4d1e5e3eb87968f0b1f5c3e047138fae1c4a3b5c7d70f091da63b587688e7f1dac39f47098ed61c2237fc76b0dfd00363e5800c8f771f2c3dd47078f961c1a3d1c7cb0f45200640188008f2b200c3ca475390061d4a3d4c8190f511ebe40c87ae8f7f207c3df47a7903e1e9a3b1c81f0ec51f7e41187de8deb208c37a47bd90461ef23d5c8230f551e3e411878e8ec3208c3b047fb8ff6203a3e3c7fb0f8d1ee63fd87b88ecf1fec3b3475f8ff61d7a3e2c8150f891e2640a87888e0b205438247b7903a1eda3aec81d0eb91f6e40d87da8dd3206c374479b90361e6a355c8290d551f8e41286aa8fc3209c35547df90421aaa2f9c8090be514763ef851c8fb71f6c28e47338fc61472398c7e10a39074e39881d28e5f1cbc0e9472b8e66074a37ac72b03a5003637a800c8de31bc400646ed8dda0032374c6e900193b6e10a853d1db53dde01d836686430cec190449989ce126221ac4e9086910de274843687d313ac1f443a986a60ea21d6c35307590e9e1a983a6880b0d5420244fb89ca13ea27bc4e509ed13e627284f89ed313bc7b44f5986863d620a5c4ef02953cbe1a08f2e9e630d0c7984f2981763ca27bac2031e29) (ReplayFast.packedGroup 6 0x112435f81e706da0ef44aa8d4502da333a1b6c7a30f020f841fb836f06da0efc0048517092a101a86bc6b70d5e430e3128694a0c3192483050ad802e0ef274dc0830af20f2474d83aaa123043c15b828f18b208aa83fc2d3208540463a187369e07127479e4c678a82179c115828d18b31d6439a4c4383ee4042618c16d00d530a601b8c1f822e050a608c0130036030a607c01701852ffe01890d897e7004c00d80c097e3004c00d80c697ab179420f8bcc9773010c0b580669753435c409490986020c2c4844ba784362c1611682428ff3195430945ef845a017412145e38bca18522bec73f0451086e2f1821b17e6317c29d857d17fe0d141a385ef18ce307c5dc82ad044a1cf438390910ff22ecc026823f0a52305c1e183db07ae2f545f890a48ff3178c6338bf318be14ec5ff821b183e2ee415682250e6a1bac84887370dde1cf437e874921c630c42a685ef042a15f41c980450ada15bc1b880690d9616cc1e78c0f1006310a2f7c7f917fd178e58285ef17fe438c6188c110af6178a582cbff21c62c146184ba59db21662582cc430af2178a3fccc291821178e5ff821b183e2ee41568c5f0a9a0d445f9853b042a089439a873d0fb61bf42f18c1717ca09040178bb302d60cde1c98bfa84372fcc62f853b0afa41fc10d83d107b2089c39c87f3066e310c7598c58866f15f410d83db18cd0c7e5d487f88437439c83f8bf318be14ec5ff8343066e0d141a082411e06089c39a873d0e6e1bac37e86ef174e0d442a68ba517660e4c022806b043615bc2b6837306160c0c326862f0cb2430c8568b05063e1aaa5d3cba717fd439e633857d17fe0d1c1a082411e0616ac14250df8cb615ba83fd07f17fd42465f9802d0afa0f6c5ea507f84822fcc0148bb2a0f30e841b2500f82de04e263fc6c70d6a424263ec54d0ad931d62fc841098970b241154c3f86060c2c5134c2986860d141a3825521be094a612c6fd17f51ec631086648f2b1e543d8456b8dde15aa611d00f0fd9306e28f85270b5d305e1a18345182b04541554c0fa1061d444074c0d8d6a1b0c3324bfb808a01aa5f5c02f02d641e25e2c00f0032051a5e0cfe90ad516562ca87da977b01140b5806a97730d0c1a28347175f0a941518529003208fa5d6c08101592eae377856c97531cfc1134ba7a1c630c22f7c343068e163c04d825a84371534022821b0af6089c39a873d0e6e1bac3ed86fd0dde1f2c1b985f10bde17ac035856d0ade16cc83486cb0f661f822becbff21c60d0c1a28347174e147c29a85210a46151c2a2823f007a005c00c804d04b60aac5d48bab071a15f461f8c7d18522fec63f8c1706a2153410d80290af6089c39a86eb0fb60dcc2f8842f082231d22bec38d06860d14155834704b615f460d8beb1846303461283510a9a0854014857b044e1cd437587db06e617945e2457d9862317c1a885e704360e341a1834704b615345d686eb0fb615f43e58c1507c215e41de8c0e975b1cd45f98029057a08a22bec54d06a215f25d5cbff174e0d1c1a2851f047e003c1b0457d8dd61f6c3e5857d0af60f841de8c4a97532f045de8baf17722ea45d58bad0af60d442a682150bce0af43ed8735044930be7f4856c9843104460ec01306cd2fc662c81a517c92f8e11f800f06cd2e9e5d38bfe97bb15041154bd18a763fac1144bcd8de61cea5e5cedd044d2f2627580d703a52f0e3bd86ec910b22141808886974f438c1a186c703da0d141a3836706be003c0088013004600ec01a8039047e149c294854904b62e9c1fa83bc97631e8c39e4ba786860d141558ba717620d4c0418be5176630c41c68bf3008a0d0c1a282ab042a2f0c37586e906e6042c0848bc5885e10446104bc38e6a41fc11382bb0a76308a5d8cbe3185e303c5d88bf1183a0d4410c8081008a0aec08490e520fd2e9e5ee8bc3179a2f2c5e88ba7178a2f241a8821b05760424022808904524396006873ca1c70d141a390e18aba016411f509d805e0b1c0b5909ca1bf149c00b823ea1bb0e6c7ab50db8a7e08ac76c8eb2a1b301ec00b80c0a1af1cfc11550d58b321fe4807c73f044906b680781aca1a71cf438380aea1a315341b650cf887243360278388a19702242be83aca193194c2128612a18f151c76050c58e761fec30750c3868a0d1c1a08a9d953a0c0c48550c187b60d9a85fc1210c0a0aaa85ec03506c542ee01c8366a1731fcc2ce50b78fe6165a85ac2232167428405650b187b60d8a857cb6106062c5a355c5b504c61d5c35550ad866e0d1c1a0816902e242bc1818aad215a232a857c337068a0d1c1a08a9d118642b60688f170ea61cba51aca5505fe28d2855c343068e3f627b5c1391ed6184a854c5fb0549429e38480aea14b020405750a3862e2dc62bd8b70a1431c1439c509f811e094a84ec1390e3208a284dc54507ae0d7a84cc3930a9a425e0228372a12b151c7ab5093805e04e438c822aa1231784847c34706820a12846c4391e65422e08b81469597151c55bc39f1ead245e55b891705fe2b2a844c7fb0e75421e2f38612a10b17e479e50838b6a175a834c46520d13e3636982011f194206205844e8bff180c2ff507f805e088a83ec0a703ea06ba7f8c0d71fe140ee10180d3207613fa83dc0bb040e071283cc06b20ef3b741155075832e1a0c255507381b2036c01050178db6))) (q (ReplayFast.packedGroup 6 0x30266268c631812309e39a840717f130266388e970eb231cc63181eb0d8209045fc82f5181230ec744854f04620b846134c7398e2321c63981eb0d8200241208bf905ea302461d8e89184e0ac42f882e1051931c6041835318e130f627884f3008a010c61e8f67181131c61568c8718e6318c27884f318e20b4c5fc8c27042a00b4769810f0be21cd43748759051a0b846048f67187a01141208bbe98e3318c35986c11902199432a8c81190e31cc79d8c79082e29fa61dcc630d661b0464086650caa0b245124c398a9e15b24b6c96d21c62fa25cac58504b125b64b68be893db27b45ca4a79987227b65cb84b713d925b66438c5114f231744b6841b18dd25b653c8c5d188e125c4b686b30d8213bc3328b9492db317453c8c47190e2f3c27684f109de25b463d8c77082a30ea4b6cc630ca631c420d896c9f8b40d41f34c4181a6080c7e280f4987313bc5ca4c0589e213cc6028f67187130ee24b8b9308ba2e32605c4f109e6302c7b38c40980f13c4279854f0a9a301c7b38c3aa1e713b427784bb09822e02543cf4b0bad25b624b84ed09de2e4c2788b8d18ae117c4b64a79988e31746448a79092e314253cc09f03ba07942778a79038a264a53cc4ef14f213b427784c1150d43c601682269da714ec76950ef8bf6045416982a8a1db43bc27684f121da2e42877c4ed09e22b122bec5e50af9430601c8545218143b622f8b96958b11dc56250e989e213cc87450eb87b63dc2874c04f07360e12871c3d7219315147bb507189de13cc04d858f07813fbe1e68fa09f47005c05f496d89da13bc4bb845312d93e8627784f307760ee4008852106cd392e27684ef1c953e0608a81469d8f00441e04ebf85e60bd414a8eb7847614ca725c96d12de12dc4704e3b81ae3fba6efc3c7034a274a6e2c6d11eea338e7a585d8993f3e043b84c8f979601ba643c4f109de321a644c5f91e6d321e08b840e979f193479d4bc7979e3d9c5e34be589de13cc5eec58307712f5626e9070979b1a0c0cb832a96c701647d1487b8dbe19aa336c6d90cd9205e0ea8fa08f4714e486441398e361e8c09c846508052046023822e8f971c1c763462d9d6e3dca011c0350076008c64c462b8d7e17821adc2cf0455008e1ad80350046328a2becebf0a071c6c40886148047008c281451d8b0a16ba281c50305a22f72281c54105a22f52203c53b044d0fb62c183bc86bb163c1df435b806a3372188cfe9044d066e01c80350076008c008800f0a8e15141ae835b06da0fb420f8cdd001e004401183ed0336107c68c419b801e004401183ed083e3654007801100460fb420f8e6d001e004401183ed083a106420f819b042a042c29a851f06aa089c39a87370dd61bbc18884070a9a0e4c0228e0706e61ba4326842f0106123c72544078046089c39a8779001e391c3798e3307c20e1a188c0230a6a089c39c87f30e7a1c1c37e871b0e6a1e6c375841f0a42147c008800f077e0ef41f090e7062205ac24a810b1c660e2421784070a32140c16381328a07029c2ce43118216107c011831102d604cc0d18e18862304bc0988067000e02aa0cdc5210a6a147c73f8d9f1a3e338c163819a861b020c1e480ac8337003c7b987350f363a5c10a810b004600441aa819b1b8a010c37480810106377c72783bf092a0c3412e822f0a2e154c2038e3b085e0e22186c01104ad066e0078f730e761d7c39e871b0e6a1e6c10a810b00460d54281823f05be05ac1868133062207dc36781a303360d2c3b78773102e1e1432e86a50c5e18ac31684070fb615e424d450384ba09a41248dde87db0fb46a6407f86aa043403f86e887db326429a8ce70a3a354429085350a3e349469f83bf077a089c39a86eb07c2439c20d841707da34da251c4930c7a122a1f6c4ef07120fb41f58be51a96352425184a1088210fc0f786c90a061b5c249451d9a9e34941e48579080b3e64113436d80460044007836d0a3a15f46738d4f0a4214d428f8d251aa2089c39c87f30e6a08541aa85e5080a34fc2bc83c90fb616642b18b62880b179411387350f361bac1df83bd092a0f8420283ff001210bc1c487cb1a6d1fe615e8d2e8de7020c2bc887a8afb14d464e8c93193e320c2f282c91ee61cec3fd87f88a3b148429a851f004600440078c8f21c6328c2f2810b06aa08541688bcd192215f42018405085e12541c483bf190e32242a685790de614722bec2d10afa1e925e6ccdb05a217945e68f72a1cf15341c9804506e1438e165810b21ce204438d90e2a1cf14d42f287f8a1c705ac09c50d98cf61a5278ec54f207d381e2a683930add35ce3a186ec991f33746ca810b213921ee1e483aa8f970e4c3e5436d8a46148428f8023002600440078d4d06da39ac29a85e510f6365c10a82d1179a1f0243dc5351b221794085821505a21f0439a873b0f361fec404c4030c2610bc1fbc64d091d0db622883f906da0e242178ebb10f60fdc67088091cfd21ee68f8c8f101305b440443f7821621ec0b683f690f7042c4048d9f10f62ec678e8f7290f70ab415d82a71c0d202608585e508061e9438e8139055a0afc16882a71ae50db61b68d851c76331c0b6880886db042c218836d07220fde6718ca70bca08542018bb10f810db6218845107f221ec5b18b6b12aa05b46708ce3194e323c1e4836d0e7a1f021b6c431088e) (q (ReplayFast.packedGroup 6 0x634209514b89a612b2898c44d2262111a8a4c09304ad1e467e087911fe51e4e06b815906d618dc3c95147a28e0c2c18388eca28f23cc1848a12885b1ea42164fa589ae3e928a2c6cd09fd450e0538988a2830a44762513f82c60bda89ec211202d44ee0ac843495fb2bf489d89aa95fb04ac0968afca27704bc4f550f3a27643cc4c0513b825604b450d499f951e0c0c51847f9933e04b455d42bf8ff2365469282bf1ad91bfe02290990dfe01a289ccd150caa346289bc6b10d7e19923c9c79307d12ca61fd84348ed70c2c17f8b288ba7081c27943978d9615a423085d30ed60e5a898c15d082511e623c8155226144d61488f30a26701a4376c6f90dd9129e25684a70322104286ac569040a4352898c36b225f18bc21b512d8da213fa895c4b916b113de36884f6a25315a486a5127899e12b283bc1d107d1019e83b8066a1ab11cc86a51258a9a2f4259cc47508ee2ce286ac6d121aa13fa891c46b08ee29fa647c029191d44861bb85caa23f04740f7511d860a0bfc507511b93fe0c2c4755119805240d41c980451dbd445e0b182f4a22b120c3355113803201ea3b5c76b1009444666d8e69072638c2887c2ff146542de85b87389023154c408510d83ae1132885c1d70b3d0e461c88e2ea213416c2095107805a1f2c5d650c38d721ac486142fd85fa2894561830312490bf6883830905fa24d2883cb2905f625f2882c95106122d82881c3d906c1415e4a98b5f08d62d4a220c05708820e22826d04d20ad440636681ff08ee13fa7d1c00f1f4542460089090a1ff29841858a44a1fb0c0447750fb86d610da87cc115054d39ee32a8e7a9e1b19cc78650f7803602fa06ac0d5143943d611982f4a1e704bc4c750ed8e0e0c327a8cf5109fd43563e988010ba542c604780c2a123005c03d5081840e06fa83cc04f070d41c609d9059801602ba13ac27504a915f620f857c9fab14fc86a4fc78be24242316c02d0c592ec60168bb09e0307fc7804f5583f63f1a633c6411fa90af615e8c6697d70b1c5f541cb88ba072a787c3471e1d1f160fc87c4973b3d545ce4c058406301206ac45d01a931260178c488cdb0d0c3364bc9867e2f22826c47720b13fce06b8ff29f8306147e04f8784063e1a640c15f190140d60148406a0431314879500f8c824202805c20b20413e7e2698f9e9007086440147c1842a1f02747c4ef1d1d36ce2a6854f1b653dfe01c83d11efd3fbe24e83be9fab14c40b0802106fe11327dbc0330a8e0e6c1b24f3789fa40e41f44f07831a12aa745c20b0a0d34c602b8384990f161c1e0405380a607ba640c23905e90ae615c8d31056e349a15cc2cd057235ba63dc20701b607ba124ccaf1916336c1248ca28ff31fe415d82d11c011fe63fc8d5089e713cc06f81ee98f308742ae8ef88f8b12dc27d479f8f8a1e7a63bc46b0982355a639cc7318ee2b44095894898ef04c4096891498e7236c4d0812f137931be1fd84bb1aa92e76745897b1d1611645ce4c278b1e026c26f84d7077d30762d980d30ee61dc4389879710023edc07a4c078b8214ca266c4cd07623f5428581d503b212b435c8ea8980b03448208f749803034c2d983e897f3023c12c4bdb8d621ae43494ba38dae198a5c6c20701763c2a271c209069d103e180904c82e3103c2918c1c81ab1b340ff900b20d1021e0438c571912314406a8171180e021c1c7843118020da42788be917b62dac12083a082e3049460540d59912035460390c702e110ce2a390ba82e32fe462e817118a2125c623417198a213c42778431082a2e3206acc57010f301c6378393010e2f6c6028bf6810f309c635854717d23dc41e1831f180e31bc0228393191225d42718c5117ee2e8c5ec80291d822fe462e8c470af2125c20387350e7a1bac3bc86fd06e60eb45fd80690866021c0b8900101aa439a637cacb176d302e18f8bd897b72f6c2918f370a8e314420f8c6e97b72f6c55b8c57084a10646288c8918dd2f6e6038c0b1d822edc0928c851fde2fdc022839306a214ec5ed8bfb0df21cdc624c2c704552f6e29d821512ea05b4097812704561cd439b86e90dde15bc3268f3b1892020c5ed4c0b98e6302c62e4c73991231742138c6e98e3439c61bc7810e792ef60138bbc981710746284c0789e613c46008f671869301629d82c7213a00245f54c03821610648074613883e184a5e3c0370a8e41e238bc6f90e2d25d62a6854f18e230144ba831f178e30dc6018c73082a105c60390c7181531ce2a7854d18e2301432d86c10d6619ac8768970986f25d46438be892eb31c42a6854f180a05bc36086b30cd6196c276897b09e225d42298970980713c42798c031ece30da638c4ed09e2122c2a683991869313635984ed09e21b04332848c978f13c42798bc6987b00dc0a34c3b811e095a60cc2b10582306237fc6ff0f05309e5f4831f21d62f62609c545007242c2604c03906c92fe627784f307a23c1a5f2c01b0022050a18fc31f17ed2efe3fd860c904b0094412496d8bca184a18fcbbf18d62f944b68c63063e0f2c7f78c5c863f15ec29d859d005a14ec18f4be592da41c46094bbf92da0f3c5f2496d97d225b45df8c630a6e311c2bc83c91f322fdc6318bbf17f214dc1134bf9805a2fda5dfcbbf005a2fe25dfcc09177e31346388c63184e2fe461e808306a6085437481072091) (ReplayFast.packedGroup 6 0x81c05d84df20f61a5c74181050c4201e40c48b1910660c0c43742f7a39216b47e4827b050620c413f857f0b2616c435f87292332058c75b917723aa09540eb81e71d7e0174120807500f20bdc8d791db076a2c644ac839716d61b347bd8aab166e2d5c7de8b48872f2d7459a8b55072e2d1a438c30313591f1663b8b5e85330a648a84729a39216b47e4827b050620c413f857f0d72476c438807907ae477c1ed83cf102e12b43e28b5312a62d844e38b5f23c22cc4235812d098207fc368872909f51f162bf827b050647242d6887100f23f248ef883104fe2ce43e29191121711a44a447c58d9a0f3c1eb86b907b6205c25685b12252242c46d89291272253419f86310f8944a63668b6b23b6164c2d88f7b0ed52ce68e48fc9106209fc63b4871a3b647247e48283106209fc2c985b110e22c664a98b6116be07fc59c901290e3476c8e48fc9050620c413f85930b6231dc5b588710ed644a458c50138da23dea63bc94f06062c5258cc303161126ee0968c769083210460389ba90e325448948942907307cc80948319632081c13f857f0d721ac435f91c90176137c2d6907b1d063a1c08286971d6e0624310883110e220e2418c30b060220c28d7ceb712b6077c04e5121840a3bae36a84ff1dd63e2a7f2d1d113290f761ee810496331afc2bf827b050647242d691cb00f2475458c91af23b647748908fe4a3bf1b1c35c86c50d62477a8f0d1db0d8e1ae436286b11486477e8a88299044214cc79a8242a3bb2c9c8edc6b10d7e1ec2890c451074244845ce8b919722117c4b851d98a9e2f428e6c6210ccd472e35f82831fca114458c91af04fe164c35885b10cd62e843b88801209a472a7f2cb1904fe46bc4f182830d621afc8e6866523b22e8436a8fe4a3b31ac435f8665151d475e1978a40a3a30cbc51f51cd93c61afc3108ba10ee61f548e68a8e96331afc2bf91c90b5a2c6403c91d123ab3adc8bb91d39d7e473a8e8c30b21f946d6185893292d725ac4b74b19a39216b413d857f0d7e46d48cc917704aa3adc0ef81d703ce056c75f810516320f3c04e4ebf816602e47484eb7a2ee3afa0b1d17702c6445c8ab8eb6a36b16c42c98283235e09fc4f1830b060246d28a8cf5922a23cc28e1c6cf0616470a8e7c1d703ce04128e6c6d509fd2e864f191cd2332290c7c58f8f1741473651a8904a39727d45d051c98506471e2bf85450b5d471617982f103ae090408248f1865e23c28e1c7d50e4e13ec4a08f1911c946d64958933225224d28d7c28304f615fc1078fc90b5e417431280df1f5246d48d78f0aa36b01d48b482dca35f464c16e49f58da6175a4f1cb6b03fa07dc47249b193620bfc47449d983fa07dc47449b78f0a1c9c8d789e3136e27647e089f4a35f2cc40d742f780ea0bda593c40f164d44862aa91209dff080c05384c31dfd465e02382309e8f3d1c299518b87f6354a886ce610caa39727b6c6c70d8a46d47b6823e9197048420948b3899e1a4a447c8b3111e232c1848886911f0c14183888e91672894459830b11053b5e148919706512316886859e918700c403d4885918a2214185830311852316465888f05fe23125e5cbcb00d533561a885791dad1fe68c587f891af46bc66a487791b60c0446b487190ee0bfc43842f79d221b1c36286bf05ee470c0f7511f8d8e1b1408c911ea387088408e8b18a38314ac29785caa37f3a5c78e51bd8bf60a9a8ddc0df07e1252e485894b128e24e44a691b9867e1f8a857c935060225423b5c76b215d46de29f8beaa36b01548cd51b399aa38ac1c98e5c96d708140fc81ff11b5256e640906492af11c42328b6a92ab25544ab845712b546c625d8b58a35f05ac6a45105a20a2b628d3c5550705417628f91a696a304b45a84bc982aa2f224acd05d12b146b6640829e8fc718bc3f14db58a9e36d28d5c94f03e6270a8d4c53f191d469e29085ca966305fc0be8b30a0cf1b1c36286bf00b6419c227519b8d8e1ae436286b1233546962c383bca347023404581eea0ef18bc1b59077086d46862c48256a33f025c0f7519d9e9613da8cdcf35047d25ae22e896aa3330a44798919783be0bca8cac00f002e031a8c9c037018e006c0a1519188ee11c45a7486fa2ee21ba786c14d05ed1f162728f0d0f89463e2c48254a31b012c0b2518b825604bc4d750398d721ac434a83dd0d2d119e235846711e93ef61b584ff20723ef28c4cbcd09c1461e26e8698a30b14a429685ca8fc713ac7e086730fc5460e50c83a5143d46065248a47074a293a8bfc305144945868b08981065e28428b0c333065a26128a8c19304ad448e8a8890522462a3a8a8d15122c229ea8bed17720c945ee0be83311e3545e6243906ea2ef087411082f0a2eb162461d50698d721ac434a47a788e241a421587a70f591f8e3df87e2a2e71b1c36281b3028241cc0f751718afe16ba8b7c0291dbe40d2603c5c5180d45b6260812d09f23dbe7b7817488ab23ec22a88fca2d7136c7cb51698d8e1b147518142a2cb08cc8b25167806e050a8b2c29505e128a652282ff145128d661f8a34a2c708843028532a2c3454489188faa2bf20bc299515d90d614ca8adc8670a6545660da80c6a2af0a54179446d88da118422a8a7e88db29dc2368a84a2ab11d453d5153a1e623b447d813111a1454623884691201453e2fc8626a29b)))) (q (q (ReplayFast.packedGroup 6 0xa1c7e48003017301e424940898a7e08aa001c28705ee3f242498003239e09ec141848d085e0e3413f83c301d61afc1ac83570732113c05c80d901b6037c8d091c120e6041c20481170242321c4ad919b07aa022205cc81704f60a0c17b8287078603ac35f8105040e307c1cb83f107be02e48c284d31196104c8e28f31020e00648c7919b07ab0f5429b86ed191632bc362802b19311bb63768ea50dfd1bb629b8d05004a372c362c57b01023fe405643d587aa334465a8c9d192232b4664835301060864015804717863b8a1eac3d50dfe00940138cec87ab373469e8e271a1636dc10c8081004e0d4c02186ed17710e5e35c86b10b0e3cfc349861d048608741cb40b9850609ec13f80eb0d7e0fc41ef918509a6104c4658019238a466c044c089197232ac1708763144d022604480451a2a009403486f70dd63b8c6de40899a7605ac3b188f2800709ec141828705ee3f24249848d01d602ec05980f9020202e41ea86c70d8a12348e0816103de46148b49175085e124c1c683c3055a1ae435f895520ce113c2ab8949081212941ec895b0b9612547d882ab004215d401e86f1011214dc00186f90a9a0dcc3c1873f1946312464c46f9998a325c6508cc1005e436a001c6f90dfe42640018029004e1df4691878907591be637c8029004e348237cc0690df21cdc1148d82811326146638cb31972326c6678ca706a202224c2c985132600a40138d28932701a437b86f90dd61cdc1b9850f045636424c2cd85236e34ea378c985132633446548cb5197632741a9808981120eb410a8109005e1bc24c9c9930dfe00a40138d2a932734f46c3898b8a762faa4c2cd5d19c2393471c8ddd1c0a3674017835301122ef410c81090dd9255624691c122d2124c1bf8021223e0b521eac28701f20bdc35c86b106ee0fc41ea869888db11b44aa494b93c626da3f1c6b90d621a5486187e2925328d447947e38c3a301a143c2f7050e1ac435c87a78c421a52214c6d3193e3e42143c28304f61e9c0f081d903ce037c07c91c1050e3a0c0df813f22e50a1e13f82f7050e10a452389870fc613142618b4e8fc71ae43588a5114aa1b3434a8607224626fa214c7a704f60a0c06f905d03c2036414386b9230a469417b876f0852138461084ae88530bdc214876f8d721ac434c44298d7e1e9c0f38429089a0da413f828713c6078406c80df0d7209ec8d0832b0506032c2d884b10fc6448c4d68b730edd1f8e3f186d3132a3cdc4c647e396c23f444fb4429850e1e9c06f80fb01f210a455542878f4e07840ec81e701b2036c06f80fb15561ae413d91a106560a0c82e9185234a032c13f86b120de1204285912709620a1c52a87e3148e12c48c2840d20ba16c47bb89290d96252c5259181025a34fa420c30316191f8e4e286cb10811d8e51a90fd12090a1e25886bf048608b48cd82f3050e0ce42d887e3131626e45318a3914d2299c5368a6f09d63b9c339862f0da61d8a3f1c7e303ee26144c98f910ee61db43c28f0504ce280c5038fc113f9264e4d88a7314822a0c4818a0b0eca05f45e4498596e6290a3f1c339132e1b4c4c68985132626443f18998955709ec1418b3693b301e41b049b39372262a438c871138d26c65448ee714811e9e3d3807900ea0d8243bc877136126b613f828309621afc4d6877313c61dbc7a18995120229ec09691c2906729bc23b88f68f4f0bdc35c86b10d2a1a643d38207218e04123d3c6b90d620bdc34a86070d321e9c141827f1366276482b91911065276652a8a530d9612c44dfc9b7130e294452588f309f604b4216c42d0fa126de5b591aa936709ec35c86b105ee1a643d384e1136612c413f89b722461dba4dbc7a7224626da4dcc32f147126de3d382f704f626e435886b90d3213844d989b716e638424dcc99d0f4e2c9c214c27f04f60a0c35882f70d721a6425884e1136611443b791cf08511dbe5218f43151d10a635c86b10d2a1234228869909c226cc25886070d7e0e6422783f9136e2dcc7a189ad0ede1ea42148a7a93671afc5e691992342005c5ab499d8d721ac417b893f8d2a431c34c47a7964e0a0c13d827f05ee1ac4107906f09022aac082850b099e24fc3d3492996822d245ad8f4d12520e946a047a7968e12c435c86b10b621a54861861d180e29543d38a53148e293c36589ff146e29348dc8a48908316c4420899d136627044dc91b9137d1e9e52a86b90d621a5430386bf233221c4479830316262c3c58883fb0f4d21c643888da936f0c2c468493f968e12c404f91930d721ac42d88695218618746038b5d05aa0a1c49f89d9148626dc3b287731f1e2e7c7738b32927f1b3c5d08b6f188605fc0be830b127d2e865b78b73861623c25b7c6cf06722dbc4c5898d13261f8c4c84b6f861623625b0d1d7132d2d768ca86bf23322d5e8cd824296a31dac4be4877861621da5a3c015003a031a59cc4b10d312cde82e835e966b44b42b48ce2964f0bdc861835e963315a42ec4957841e04124aac95512ae2dbc22c8b7295571ae43589186935b278c5d086cf0695103e20791b5164d252636386c5221124e687f88f4925325445a889c4921714ec883486fa09a417a419c90b129d1e9e09687a68bab13dc7a585d4906304540a14729843a090a1cbc5570a650bde8e48fc9050620c413f85930d721ac42d886bf05ee) (q (ReplayFast.packedGroup 6 0x257c5bf845912c5257e22b847112bd2de64ae8b7908ca2df27abca4714de3d3618588f696e7087c5b94f4b8c7e0bca7a3c29305dd35ce80481be845f35cc1174f2d8056068c0574ba58a7e2e945624edfa1da1cf275fc2ff12050c065158a47060229ba3b1c3490ec51e4e751902283fb07f4100888a8b6f16dc3c94ead8af616725d4c7092149011e10b80468bc715045d485e28d4314ec81a8fe91c0d1a7e25d902a89331a8434f83fb086a12643d6c7bf0f593a961a385c70d913a062d585e0832b1b6c26785048297133c0a54191832a064273fc6d90bc1361633e8d85095939d676283d51d7539361cc8e269c77065c6e18f450d060ca271ccd870741389e2a3835e9c0b06cc0a14d858a8636122facc910bf217d40f4844a977b1ac43578bbc832306440104ddd8892111c0f386bf07e9376e1038f0a9ba301e48e74dcd8cf212ba6e5c3ef07e21ae47dc4dc3832e3eea33fc73f011119f633e867f0a6536f606f83f49b6f00ec1b24da3802a007c0a14d9d8dc214126c3c03506cd2e263298b889b0b160c2994d5d8bba1b225ccc39d219d2e2e27584e709d213945cc83771715355636d906e9a831b6c2824cc9874e33242634d3d8b7a34ee36f85e09a5718f43314d298032050a691c73f158930de61b8cec9a4302440614d1d85a22c32685c03717e6050a684c033183d0ea627584e70751131e27384e5098d2ffe0cc8c1e87ff139c27485e507fd230e07f8bfe8f3f139c27485e50836230c3cf83fe9187139c272841b098d03f68d180fd118533ee00c841099a313a4272816d083211f4668879b0f6933ce3dc877e874f13ac2738579074d33b627584e921a10ea604183a899c306942644cd189ce13a40858400999f0ea4664c7790f85331e1ed80c4998b045c0104cc186ae3d1a65dc6e50a0932e63728eb886df01141b74181807615141e78366810b1d24042824b03021ba265ac5f1051932ce32d83950ae532c62bc83ac80d300940344cad8e6a40d2655c783086f1cfc81a4137a25a407421b40d781ae04da654c6190c3e301a653c3450c7e1b221aec09b06b9325e02c8c96994318f43324c9f8dca16f428581d907e9326e740823e992f15741c345fd8c0217f43644c918bee17d43644c8781ae3cb263bc63b0c7214ca614c6d71843128c3324c1d8b0a2fe25e4c6e309c52ef61bb8ead03ce0fd23c3c30d0f0e1bca5dcc15508ca44ba5b7c28501d217245b744438dba1ec2037c6d120d501b6221805707110006037800100d92e8637084870a092e7e0a080bd038d2e761c191a7172f15643644b9187be1ffe2a2836488c311843ff4b73843a09da5b7ceab19d209da5b5c20106952d8610086d3183a0d2a3a8c5b50bae1d441334b198d962c6209bc5b71fe204dc13347ff8b661b2c2b485d90ffe20143d78b608e3300bc115871902652d863cb907696bb17e42064b5b89b63a2a5abc5b30fc52d260698f8c968317ec1554b3780760d8259ac6cb166904f671d8ff1026f1e5c3aa4087810e318a002c13d000a04da599d0e50445270626084b31381072e25981ca964f06f46144b138c86455a588c64322c909d62c48274961b00a41144ac58a7e43c2555c6e122f12a1e33c8fa494d3192488b4a3982ba403a51ac4eb1f8904e608581388d570cfc3554a078d220b72501c6cd09f527de0ff8f6e872f00b41cb496b973a25ac5c88b9692d72b144b549e391f6455452c49c591f629ec22f8a76937f114c23588fc937314cc8af915b08be218a4dbc587077126ce4d98a46936336346888dd3121639724d6cb4f137a12dc5a6499d806a1f9a4c9d0890c2d261625e84c31725255672a8e290726334a4a4c20f1e1513de3688a8709ed24de3688f5b0bad24be1488f5888ab1154231846f14ed232e29d8393008a1be240acfe514a11f8e3f18f8e900f188424947e3900e27d23d3c419084639d2398c4250842105c6aa46ff96c2294a362cf6907d90bde1068f2e808f011c398429985ba20c416b42878a7639fa01ec6250079036635c86b10d2a430c01ec61d1ea5000e001807905ee430c7ab400385ee1ae4358869904f6267414380030d7e00f440b835906ae0f34362821d0aae0e8414c80592336419406c809c8de324dc64546ed860224ba362c6c5050e000c3d38fc922451b1614382f70006267413d803d06ae0f0c075838d055a0e843f185551196252410f82998b12095414c8532807b0a1c00187a71f9221bc4aa8557050e134c141827b133a0bdc00183c3055a03ac1e691cf0de200f446586ed2376172c2ba8589130a1b1437f8f9b008a3422376c6bf00b22d8c8cd844b22ae1bb201ec2ad0d7e39e468e8d9919be009429d86f9072e00f46ed919b0b12466440a4955850e000c3d38fc910de0a0c13d899d05ee0a1c00183c3055a03ac1e686f10fc6232c4a491a10022430c1b24949930a2524362ccf30d8a359a4a4c9551291261664686c51961255602186fe9293368c8838cfa8fc739e46e18d9919be010c29d86f88de30ab48d98d110aaa397c46586c50de2087c2c487e30b951b1688386c5004a3292378cd670de23742465c53f0a6e365a3d3c6b10d7e473237fc53f0df300a476f822a81930fac06446f18af23e6a376cf3d11960b52001c2f70d721ac43d380028c0b179430743d58c0a232a1cbc0812169048685082228007) (ReplayFast.packedGroup 6 0x28d4402802d0aa217ac399913e8e87088410e814d05c60bbc42644d5864a0cb4422916910f221241a491550b661b54193881b04420074297821d043e0c5c6d38d6d0e86200c6f883e720760f043cc871516ae3c3c26a906d04ee027c7414b578d623d7c31091228e871d2c3a487430e6a2044112853b1df921e613e8868864b0c9442247718ee61e5c38984b116922d845ab87711d3e30041e5805d06d20e8443c4325864a213a8b4c32710cd0b9618e82e305ca3b92740c6d91d0145961e283cb1a19456e6b682b31a494556192885116e720f4197884e864f450c8ad9154864b088410f8325064e078435c8b72a2b708746569157873e090a0a5c4110295455600a852506c945161008b56a287149400a8366903703a42e48b728f5b1eb440d513f8b6627d289dc6790d2d44be2618fd08f5708843d550fb99ee0b8467e50158442087417882ef1b471abc87647ab85aa40646d146a98d6e1abc80a832886d70dac3c787ab07d21aa487d5129902e02dc804512788722d8a2c6c329064a163461d46618cbe1984364511f8a9e14ec2b751178c76157a023c553008d442e6808e13034a34ca83bc3fb1a8d18de31b90769df716d477d89f4a21313048bd5107891619a287fc63f0f6143f686190ed83ae0d3a3d8c6d70f611d763ae8736a1cb1ae434b50d186d634da867c6e1090e19aa861c63f05e942d636d850aa1471adc34b50a1865e0d2a844c6ad0a1541de1fd913a9e3f080c78f4bb98b6a11ca3add0e7177117c62f8875a835b06b45b5506f814e3012835c4490d5e442a833c63f05e13c8674b90628eb7043c18b828f0eb63c827efc215005a020c7ef4733842a14fc2bc87330455419636b91cca0c7154c8cb505f8d6e1a5282bc20301e5413636f8664a083080c82084fca05716d449b501d840624da59ac5b3202511ce2398b34a01f121c6564f6f83be075c0e14f0385223d2a0c3c187027e070a764c601081939ee6ca82c11c3139e634786890d91380e31186689bf712d426184bf13cd37d604c83c087570f841d54df38afe16043644def85920b0470f4deb8dae19aa4a8c1bd1d1520ce4198a6a8817102c4a882ff05f62b626cbc5f9082535c635f86b10cd535ae30c861f0a652eae39b8515175532de6cb86551b352c5e73d8e7895871b8c7b74951924a0be44a849358dba4362205cac3126a0c1458b40ad810602b20aec37d02ba112c2058532995b1b6c26c85048273106409c419b86c2066c1af4bbf83f212dc27e479584064512232c62f08ca05542d980d307ce1e5421a4bb18c9244fa4c9c49d07a91f6e2a790de87fb01141aa86eb0dd20ff484c44a18aba3b1411f4403a286228a1b9c58b09420efa04dc09b0b1e095a1b6c5fd082504d609a836d1a5e0f0c59b436d88060d4409a83c907960f0c1c68dfb1a5e37c47bb8f710a6a148c7008dfd1e0635b42a68df7042a0db42f28df9073e32dc81a8cad0e6e1f6c3778ec886db10c42a68653082e17941b6800906e62efc3bf440387860f2c1e48135080637f41c68dfb1a5e37c46f68f771ee20e642918e011bf235b43298ac50e761cdc3fd86ef104e105c7818df688072cdc697436d8bca14f4218865308061e6c405860c826b0f241e583c306da004c00d83670a4204d41fc902a8c5b0b445d8413587860db40098361071a264c3168d6d1bf237dc6fe816d083204d2316c3c306da004c1b3854706c2041c4c98125073235b46fe82bf1bda35c488c80a70c590db6807899300ba0f0c09283c90796164c04f8def1be611446b58deb06be389c1b0836d1bed37ae1e583c91326403c6f984511ad600ac6f54df39bde264c6f98d6d1bf237dc0b6810b058e2ec26f9cdf3201e0f2480e4df3879637ea6f7d00f13260f241e5904d1ad637e46b8c993078600ac6b8835f1bd737f41cc8d6d1bee37b410a903506aa042c02291190e6a028c3744d718a8e380420f8df69ad710446b884391ad637ec7f48df49ae337cc7f48e029ad710442178d6b1fd237bc6b84d6b9bd635aa826d00f07920f2c20c8df71bf640767f48df09bd740746f54def9bde40766559098984b309439e500f93260f0c1e483cb0a5a148c1b3835f002240748078419205737ec6f88fef1bed40761e483c31bfa35b46f88df9206a0ef41cc873507c237b437590e6a01f37f44c9816d0786148c1af838d1ada04d629b802b206a1cf4647871b0dfa029c03580090269264e1e18125201e32dc1e18cb5006a35b46fe8df91d3214fc15f8e011ee6194c4c9500f996e32d401a8df91d3210947004ff58bf23fa624e84128d3f0fec353869e9fbb07d40538fdc9fcb0e341af4fcd8386431c0df4fc5a1460adc3a487351ee51dc63b987970b66034c7e680d30ee61dc4389880101e6418c04f859307bd3f0e2788ff49f7b17fc1554f6b8bca042c7b54fbb9d46051a1adc54106b533160198cc481ef0e6c84a40f181e2073407b4fb9867a054c3954fb1885a13ea7d2c67b0e213bee77d8ff29f1b094c049919e9ef703442da880f1f8603d27b7c63f0cd513fe23a84fe99c716d43688ce300dd3da61ea9060996b0e7c8124963996a45fc4b14cb5860e0c2c48c4c59821e316465a4f5b8a7608925bfc583077d2c2e4a28b0b05f62b32494c3d5210a0b5a3b1c76312512df6016822b214202aa5bcce5f1c7e0f24688495f96f2))) (q (q (ReplayFast.packedGroup 6 0x31da30dc6230c3614ca3b8c11505a6051a3abc2cb02d63daa3a4c70121491c5636885d88dcf034439944fd8406034436884e50b6a1e643c787570e2a1f343fe8f1704ce03d4079806f09fa420c2ec8043004a0f2c2bd8537072a16743f787f70e923a5c37e870716e23c7403590a502fa3ee2341c4c320dd0ca63738fa680af27144df890108b22a02029c05700a5065e0cb868320ea3d14194476584121b740c68e8f09ae4012073c0e700411cce1018f2a8dab406414246a38cf21a52339c2c1044917d610a8b328bd707ec03285739daa2c622b8c03b2115143e2b9850f0ae115460138c308a5715545cb44ff8f5a18da26ec48d07410a7e235829e89ab07e488444a183fe13fa24dc05909410f0627885f486b714ec625425f8a62097a123c531048d0c9e33c914a863b00b41ad42e38a763122102c6e3069d07f610281fc82b7056c7a340e584ba0c64072429f83e645b2130c34910ed097e32191ac848f190c14f4185898a26120a5c4250f4d02a62ab8f6c803f02a4123801f02963ea443388570502214426a8fd0829702a40a5882d04c20b8c0c2825f0406091c110821d043e37246f085eb1b55052e14180a984c2091c00f8319067e14c4292852f0a56052c1e0831d09362144434884d0b6a1b4c193886709ca3e2c3b6876109ba41ec0c688650ce640dc3ef88490c6202a226ec869048e0f04428832710ce3e2c3b987d5040a215c78a84d5897e217a24dc01f09ba12c41e0824710a23f44433431d8a4a0c74760852f0a4a052c00f831d017616bc10e82211ff60bc218ec01f0296081c18e84d7200d0c7600f8221043a0c7426f8e8705dd0c76110821d17621dc42a8801f078209841238319067e149429785af10a221a4431886b10ca215c2da86d30c5e19cc18e87df09ba1db47c58866878309fc0a54247848e03ac00f85310a4a0074297852b043e450c1e180bb1f92137c83d81c7031a205c24d859307be1a6c1e08acb1f6e42146ee89b91361126e00f82472286137c83d80bb102e126c0c688651f92219c36883190b6a175c402878500f2088410f8f59109e19cc00f84df002a2e4442f83a309663eb2054c0a922b9126e4348283048d0c761e181c71ee21a6a172c0df1d51091e1308247065a212441780a9061621aa171c6d9003e16ac7788864848f091c428425f803e3f6c43342478502052e00f9019105502a6110862105ad007e41e801f105a052c00f82470442087c7ac885116e607dc110821f1eb2213c0be8fc910ae0c64292852f050616bc43482890da63e3c43287730ce612f43c2849b18863f0405487871f69052e13f882d003f091c3ee8221043e3d64427801f10a2097c0bf84e7063207d4068833f02961bd40e982e30eda1d543b2884d16d63b9c35182e1101d052e110821d05ca21345d8814a85cb054c41742618442087c7ac884e803f007c130825f01d6091c110801d043a005405f884d10ca0a242d58857014e43ea00fc85104be07d41238221043a2ec400f814b05c613a4431414b90c60554417401f8442087c7ac8531003e052a171c31901a20cfc110821d0dea1db45b586cf20ce21aa0a5c17702fa052c43a42898db63f82130c31901d6206a12fc25f04c20cbc42842618442087c7ac825f16e621ca12fc7dd048f091c110821f1eb213545b987ab10a1091e43384e5107a07e4110821f1eb2213c0be880306320cfc10e82471abe35a4130825f05c621a436882e5109a405414442e38442087c7ac884f1ad20c7418c821d1abe097c13082e3109a216c2728319067e088410e86d51f161dcc3b681d30e661f7a171c31904be0984272833f10f9091e433883d03f2088410f8f59109e05f4401824705c608746d542e389ca0c6419f85310a4a14bc295825f05c6213413f88511f161dcc43c81d285c70c6412f827f0513088410e8bb110c6139418c833f0a621494297852b10a23e2c3b981d302aa457a123c867107a07e4110821f1eb2213c0be88030632091c00e8015105a02fc14485cd05c617ac67e80a710ae16ac5d28de68bd70c64130882d01a2139419f831d0bd6213443ec2e50daa216e14088508bd7139418c833f044208745d888630502214436a8f8b0aa21db42f5886a85c7173400a801d017e20b441e821d19ee029c42b85ab174a36c2144c319105a034443384e503f2088410f8f59109e05f4123825d043a21a414286d1202a3bfc42682e310b61d446d2853f05123e6a42dd015109a1b7436883190b6a03442728221043e3d64427833f0a621494297852b05ca216c43cc15322bd216e36884e50dea074c3e687fd0eca3dd42eb83210962164c337869885c70c64068833f0442087467b8cfd05c64002401c803063209fc140882d107a219c4348f170b6a1b443aa8f050faa1ff47ba8bbf0bae12c44328593108b19e438848038442087c7ac880310a120ae18c881b84ba0a12401cb731b911dc627484e710f91d0e10584db0dc2142a399c6291e1917ae31787de8aa3088410e906689ab2124427833110790c66422831904f620b2192c6b90d310c6618c884504f2214218cd169108a21e418c881b04061b547e88f8b1dd611443b8885a8633211419280d306310c9640d885a863321148b4832510f216cc19686d50672080c2728221043a087c41584d51b42371c6b2831906361d0c0e990011dca) (ReplayFast.packedGroup 6 0x30661c98ca298170504605437f803e07140e3803320110df61be837f183106460c884a88387007c89481c29bbb2fb40f74dd3873a445a6e4c01b07d9371e05d81c1902e07026d8cbc104512dee35d814293af200c5c08b7b0976275a401cdfb10051916322855e986b191461a4da78a8a42f26d0c34303dd357600f8d6b0d2924fe36c85e10d7224fa033c02900cd18ae357862a9ab31994565866a8eaf009c3ab4d2f94d2123a695c045008636a2023c351008d33f6512891908ee2bb267bcec5124d33ce11d8cbe8e831d0483146038c060b5a65fc5a10b4e3be46264b97972e0b2e16582c91aa1225e0fd8896994f190c1794c9d80761ffa633c47715f528e62c8853282bb319c0ae8a38993705ac6a74c958d7e1ac43334c918c92256a644c6b71911156e2ad86650c7e08fa644c5910c8531ee371887698d716b42d2864297db005c5f64c638bfa104262ec3b51d5121e637188788383081c0e04c578d92215a628c4a70819313632186b2988f1b5c4284b3b969a2cec25a8b4e88632b5c218894e98873f0c3228532984330842494c3586fa157a618c1ff110d30b66b5913697df39b432a8e68962f2fbc64e816f19bd2b6e56d8b169037206c20843878a560e1a321c6470c8614ca60cc67d095b0644256458b8b161aca4fbc9f70941192e32586b297db006c0b24be997da05cc5f44aa594d21242488c9111c46195c70e49118caa196c70f4503954a0bfc488413b8a0604ea607cc770cc9302e09f907298071a5c35b855f1df12ff65ec86b70f612fde04680be97df05cc0b58d5897db32540b78cbe97d305ac69a45ff845a086c2ff82e910ea14ca5f0c08d22b12f7e116821b03de3a4442b4bd98c422f3e36b8694977f07840ec81c2976f1adc3568664973b06ec0da81ee87c30f847584b97859634925b9c2c721252dc663b86c096d71a2c42f4b57847e215c0c5919496a3218c0614b4b8d9208fa5a1c87b0cd2150c63b4b33822a0082449c10101f207ba444c8891126220c098887e912704b409788929113222445d812b11292c7e47788eb11ea23e42db88fc95a72b4c39e4b1b813a0082569c02b0e361c1c83842cb858e0b2c6ca4acda1a6088a3b5c76b215e2d423e5cb4b05fe2c7a200c7790f3632c40058400815b00b43e580ac957b2b4c48f82ff157929e60b08448815b00b40564a3599e611ea4eac02d1dbe2b122f8ce511bf2374c70885f11c7d274604182ce83270b1c1588d2e831f064c0c78020813302641df484f909e46524e2c09b179926fe839810493732f341ea49b184fe226a4c2c41f19b91aa614886a892eb0e6489340e581ca09da02ac2690135014602a805103dd258e022839302d6009c0354103820607ba4a2c1b103dd21f633d869690f318fc33243bd877a0eec2c584aa90ef18f4242866a810f14fc1124053810e014a295c0870a5516a604385a88cc3021c3304875810e37ca1b6c08706d921ce0438e7890d7021c7dd4869810e3e32433c0871f7921960438ea481fb021c07e4793810e1e4a431c087234517f604385fc90bf021c648485b810e2e7242bc087193521460438ca6909f021c63d466d810e19b22ffc0870bfd213604390529093021c774481b810e416a40cc087204d1e9e0438eee8e3b021c40c46c9810e3cd2360c0871e211aee0438ea28d67021c36441ef810e07ba278cc770ccd13b6043821d0d0a1a2c2d28f350a65077637084831a55021e27681dd18ba00d43f380870d750c7e8598ed2859f3dcc0f5c02d2165021e64484ed1596314462b84ed21d230d427681dd18ba431c01a854706ca2f6418f802b010e0e340f582cf0f061c7460144ed976e13b43d38c4c89db1b0435987a70cce13b4278884e8f4f2fdc3d38849005207ac01d854706ca0e3462b8c6312ea206a424c7a71092315c5fb81eb1e76318c5f4864d12ea20ba424c4ed09e20e342458c568f4f11440b984ed09e21b044b590650f4d206e5e78bd08ff31cdc3778c7c8f4f07ac27684f1123a248c229891e8d771aec35986948c2b14a431341eb83d61fe442481eb810e185436081eb045a0bd43d3881b10930b241608c2c90371e9c3fccbfd058a2fba3d3ce8918322fb41578bee8c2b185416382c117c118565ef82c317dd13be790873488630bec58a42cf88623b8a0f2c2cf044a1cec39c87fb0fe6185428c8f1283bb206c043822d0d8207ac17a81dd0f4e079427684f1091a21443108849028a0bec3fc8be883bb214442d88570f4e079435984ed03ba13bc426485b8d661b0433548578f4e07942768a7890a31e9c0f28e4a909f25ac62b484d86160d3c4d647a789621aec35986991036322462887a7083a0f6c605484983ca13b42778afb15f212dc4d3482f805e2f42416c0110036051a0f2c4b103ba07943d381c50d761acc1ed86988f570bfc58d47a78f561e9a415c963168625141848acc8f5712c40ee81e50f56070a40dc4b10d761acc34b47ab89621aec35990c90d311e9e3d584ef0f4e200e77a89d5096627423fbc52d0a4616ba3d5c7ab1f42311c1e390c117b11eb60078c0e8f573e8463583c5188d1e9e27684ef0f4e27a44eb84b913e51e9e27684ef204206145bd479988d23d3a3c3c4130bf219d434b478586c20d7c007851f070d1aa63548ed705e61ab487645a98bbe35722d1c5a30b5214ca311c5a50b5a)) (q (ReplayFast.packedGroup 6 0x90a8aec6431d6d098644280a704c12d2e5a58242a2b308ec17a515593420c2c46a4ad995b20c2c49240238046334a784cf091ece09da0f6c1ed0d8e3aa2828c3790b8a0fba5a7d05123112c5658a8b4e9cef39dc213841b1a8d452e6038ea8a0d741ac2235143a286451e015802f19e1450e692802d19cd442e633910aa27f34946c5841f1b2944c673b8e53083e352a73bcd511cb210747334d579aae39dc20f8e6ea23f334c6c58e290d423952889c11714f1431600991129f2f038c1fa445788ae289262ec02101c63172558d0c504492abe0ec859e954f1b6c7cb4a9fa23e071a27fca9f154e2ac427f8aae9e23289445f84771105319e0d381a919cd2c0e6338a2495db1b2c2eb4a9b944a2a6c4d48b0315da3c4445f45018dc213c21b9c50106e5447e0a3811303893eb659f8d2890073eb431341859006447c0c2512b95a22cac19889bca25310e47a2510983c207640df4b3d9c2a32f46bc86a11c11039e59e86b281c7038c07350e584062cd2851c6b121c92f7635790a28d8b1b145ee4dc9881a10446e484a69d9342fc2254b3f837206cc0f74b3d8d92172a48fd0c5045511c61858ad088af115c238891e92833be434b44bf928212fc2598b3c93d727ac4de8895228a276a57fc9a715ce12f457c49d78cf23b2225cc4b909fd12d657c84b515cd25de57f8aeb09662bb20c2c803030a275a4b9c6af221125068958b3e926724cc4bb894109fe25ca88fc9d7097213144f9511583fe2cd2884c6b70d7e302a57fc4bf09722bfa85fc6b70d7e1b0c60540998b0602624dcc9b9217d2b3e512891b06162b3a33ec1b716a112be33e84aea2071b646f386949d4f010c2a78ea69ea322b405389948cbb1b347a886cd0cb943ee02291b69db3166c76c8086a1ef004c87b50ed8af23e72833c63d22291d5e32a85390ead2c260098c62928717ec833492b89b20c9248bc9171256250c17d8b088cdb19b400f85b90b7630b2874c3790702122a869c8d105fe260a3d5c7ab167d42ce8598900a16f37c469d50b394a20bfc5184a29945223d2438c439234d180e3018c1484c3098443850af85021d8a838c8a111620c2c4404b5f812a07ba56bcad716be41c44a74b5f86120c145af50a584fa026a83ac987014e228256bca2515ae0c2c4915071860e25ea837c1f51115416e10181f910fd3a9e753856ca0a70d9c009836c8bfb17f42064c1585ae305416e5037801e0e223aeca2508d211c44914227a16e089a189c3130eba08aa222c445103534c664b8d30a067046415350278af62e92128c25104ed408632182f49a6329a41c18d310ab20bd280ac5c901d209da6d1c4471b461122694c00f1a51401e8b38be502260444449902c8c2f046415546118c2e144c308500584da46827f7cc0705c9114e48f845312393fae31e887a9fd316d480940dd81ba45226f7c11d0655366e6f78d7b058a366a5d8c11905512d6660383ee894b123c5d89061094a0f525aacd79105e36aa0a9c153164106160c289e8965b20bc6a74b15962a2d645aa84ff16593f864ca817d147d3f7e2128e589fb736241e48d9291bb04c409788dc9f870d7475543b386f20ecc2994efd83be3bf27dfceef0a1534d633e84aa99131afc6444119823234d22dbc4630b6d3ef629d8feb044d3eee7f7852d1fd136868de85fb023a04646d082a48ccb1b5c3324dfb8dba37ea7d6d18510bd162e2c3858a9f4f0f3474c4311a23e14ec1884fa1861645fa7cdc6870cc53e3600f86c09f17187c3604f6d868a18fc43a4f6b9a2238fc1e38e5a9e8f1b5c6074f3b8dae1a5a626c34518992c6e8048b1a9e6b384c68981a31a953cae898896a9e43000c4394f118d963f721b9c3730d65264e26b81c68d5b3b144c990608cc71adc35686629503352468881a31c21279636b8a8091c327a44f2845f11c13c3e60383f49e1b1ae41fa4eff8a861a2c43a85ae9dfb075c0df44ed8b5a13b23abc41f0ead35ce00f8d729deb14fc75641638c92058a777c039220521f636e887c8f331b343cc45a3803e168a775c49d079a14841df801b0a46104a774c07700e63b9600f80209dc7169c2d08edf803e14ca364c22d0d913b5e2749032835b07d40d6422f842e08ba28dc3531fbd0ff628d83fc81fb005c07e40858432021206cc01f01b120be2a7882e9473007c51c4ed585e645dc7484ca7994e08741774b5385de0bd41108642958345dc7df496186122d4a3e2c307060a25c2207c40f0f8910c6218896112460be4499496185fe0c14560492b922e0be4182892a8f571eac4b04de385fe2c8a333cd6b0ccd34d608e81ee8577007c83942b9857234d46bd82bb1bc528e67a98a3893a30f244e84ed3812e096a758c63d1bd53a968a3890522fe2952751c49318a53a064808a8f0616294273cccd702d6352a679c6d9045a086c10e8cf29887296c7434c0b98861aca540cc7709e21a143594a5b816202dc01040d59442289406a88ec88b7296c22d8a811201278e00f8c0b05b9119e4f18467120211bc52e4e4b85224542711d141148537ee33c86b29503116c2318a80864b1b6474085ab064937e609f8141004137ce10380bb020923f683d80bb102d116e52d845b08ea23f252dc8f514ba117c52d44a5894a127c5c8431f805a0c7a6f8c5b90b76186c89b46c984361b22545ca8b14fd379e35686b90bc1) (ReplayFast.packedGroup 6 0x16c48318279101e25fa2ecce930fa6440446845b98bb216e44cb45d988d619342ec88910e070a0c4cb870308d6263a381c1ff0b62404c2c986e9133209fc4c3830517fa2602374c30b04fe261a2ecc1ff0da216c441f883b00de404c3e687d30fb23c143c78e931002176429b815712fe17244c68c412076300483680630792020c7038703015d055e29b81ff09ca0cfc068880f1e2e415c07a80430a9e15ec012808100ca15bc3f28e970dd2021481f81570e5516ee4bf85c9131916e641e85b90b7623144cc8d6b0d7e4132462c30b0502261a3c0c6b10d7e1204462475b8eb60a044cb475b91a20c0c13c897f0eb609fc448475ba2021f4c74981ff01a203d402f9057130620043e6878f1e0a1f443d784770d9a420c2da8ce307920f9c1338561045a08c4534874713221e043ad46678dae188c2d286669d7f3afc529505d8a822ac275fc2831c6f3afc519499f933e240255cc2ff060a2ae22dbca49148a27fc51385b71499048601681210155200e82e8802979700a45e54db589be071a2a9c5531b6a38da8adc8d113060c0c4cc49418db613642d68940835707d405381aaa2ab137c34d51518176401a53fca7d0ad229fa0e2c207038a04fc0a082baa267007c5d186630c462f3a3f1c5b50fc53fbe2d785831fdd44c66a68e6b05a23642833c3db07b21a6a4e1cd251a6e35344658c988aab155468a49c19382270a4b8c42512e115566c890671cd103262aa80c89cef39dc898511587263412885c01b052e2e525afcefd10d23bf4426494fa2c2253c5af481b887a206a6e0c351008a44ca2a9c54d0aa6370221dc87309c210ec6e642bb85762cfa7ccc53f1f322b1287cc52b071141be0c28e2ca0cf27447214f699ed23b1281ccf99044938b67318cd71c5a232c6c7503198620b5a7d7c21d00b200827aece3119b6364c4658e689863151c6db4a1396be286c51089811eba284a30ac51f0c29299e00f8ef91e75298e5468569151d295e1f78b971301270e8d889c2946f42fc227494f946e0cc44c3446194ce29bc52b8a6d08c2298a0fec1fd186123260fe894f03f623226e4c1f320dd253e0fe8c31129d30d62dd8c3496a303140dd8b508d8b37243624f3586ee2d6276bccf11a320b446734c31840630c233ec0c5006e19f2432c3bd0951191e323886486f7003c00c837a9da7064c8ad46ed8dda251a073c87501cd38166b58c7710c93776364823e84b70e641f8409384b63b4c0498ddc9bf745a473d8a249b3745545124d85828e422c8c04c23812a3c3a4fbc53b184615ba427c03b05311a867168cd71b1e1a847314345868a27da420c84f0f591f2e42087ca9abb40c45cb4b57822638121a0c6e120cd09461a08dfa81c303841284b3384422cca0aec52302b90d0e1a18b56997f07d47d749f78db232fa0e1c207038511d623a89f697bf08745ef45ff844217fa0f2c53d03c92cee19e8ed6959f150c6c2499b8dae357225fc4bf16751d7604183ac82932a6c1ac8149053240642a28aad1536052485183cf07b63a0c0e3813f1d0e0d6400f8285133603942c2915d0ec50f4e87083a082932a6c1e7835907b62ab40b181490a1a1d741e98d9b028a2b3a754c87d1fb12b3e1f7898087a7428c7418ea907a5052654d83cf06b22ab40b182851d56164c1e98cad02921d744a58ace87a7164c745875d07a53ade7988b949bdf11dc46843b79f2619e41db8b948ebb1d745cb8b4b9f0235d20a4cb97029235d2556c3d71535219e5cb90f91ae90f4e6cd911482c72a6c2d681630db6136434b8bdd202e075c2d283d31d6e19d48a8484186162102281c50315590dee1bd8f9682c72a6c1e98f351bde09e416e82d7022a0d042d285ad0dba219c344848d053234a40b180331695219e79781d70dba0d0443e90a317ba3adc43349b9937216148b14f35a03237ba566c02d159937be246828516061d8a1e9c3d30fba2a6c1cf83d70a8a0f4c00f8243050a08dc36d894097db40240e24b1b850a2b6611b827687a72a6c1e983d707b60e642b8848d028a3a1c5ee844e95af43d40f3904e935708cc072499b84d208d458d4787854e37bc15243d3803e2a6c56b83d3091a40641a08279172e266c87b90390b5a2f7436e8f2f1bf61a5c3c381d71df2113c2ae8c3493374064228859313360fbe8858f3487a72e5c56b8a9b07a612341f784510b2644521f7c5db06ee07641f786b1069d266e4d489ab17da266a56bc48d22e60a12567ca2515ae2b6459a8acea3030444227517b9d8a12328a8c67b18292a6e8648a9aa293029c454505b8b0a45447ec5033982203147ff82aa9f873f0c80a4a9b85ba2a6a7eec16f02e632625f6c5b51e22404a04cc09917da2dfa54dca9b141e051254dd17b0fba2a6a67ec5851fb24524819915095372e5c8bd8a0f0b2609e47978a9b19fa07c45118fe913f13c460ff905a823b0a9c152811d1e4d33f65128a9b0d9a33f4788847711aa24947ee8906a2ff08cc142517b972e28425afd161142525de36d84cf2275026604c8b5f16fd12d64bb84b515f528468bb8a24941f406475244b99422287450b8a1b143e12e450751798466249a8bbc8ed0616284a8b9c927160708cc534475d8eba2c0c48e511591da288c5109115143113be2778224a17f1abc85f4e7b9cf60b141648d78a2db28948b4d10d0cae196c735515f847e))))) (q (q (q (ReplayFast.packedGroup 6 0x1da624a8cb08ecf15e41e48f988d8f05cc5e5460f806234822ddc2b11c0115560228bc32131142664591151a29136e1e48e42894b0fbc0ab448b9d8a17fc534444d98ce112e0e381568883057c17743c19ff61dbc360437f8d5e1adc35f81c8862b06f41ec919283c7078c60686b503b62e9c18a859f0d6a076c1cf8fbe862b2e9c0f186b503d20e7c61041e983d21b0c629896b10de0e6c22641e39862086c116824306fe0c5403c908f003e086c11681e90d8e1ad40f186c3078230d42259085164e2b3c63f437f843608b419acacb04850c5635a81db0d862b2c8638d5918a614244b541ed862a03ac1cf902507862adc29285230a6a147c01987ff212a066410380bb03da3e0460b8115055a278c19a81b3167e0f3426d849310321104326807d048215546d9837f1b2635846c18d89042e33521bfcb7d1562346219acc17006602ec103907b17da3a1c792804d009e185c86184a483db0e7c81280bb040e2adc292851f066a013c83c844103120dfc27983cd03d90cd61cf902501762adc29080330ffe0cd426d916b201641ec1ef86b11b7a37d219ac39f0066128c24590311b090c5618a8033073e01ec024804b218a050c8249091204a0f0c55b85250a461ffc84a85bb09260cd4326884d036e340470b8d79107638622ddc39f212a2adc29190c5209200cc0a1807b0096012402690910a4a082c2dd4315873e4314824803300f60124026804b0286424455b85250a46425418a85bb909a16ec60a863f1a5d0cd625185ba862b00cc1cf90c50286066482482ad21222adc29285230a6a425410584a3092619342dd8315066a1d9c3b4873b102608943078d948a270e5428b851321bd287624a83d4919f233c7e888c693cb3b4404190a6936309a412149999a6e107c71948639c2a195470c466b8232185c33582e710c5265e1418fee932b00b45d649919ae227923d9c5830f65263e0f981f711e5263619e8339144d26260168310930f0b745cb8a24808f28945108047143913560c78f2688d711ac7b184d49307435c32149818a662dd4070497f8d72374c79146138bca184a4b9c53f005a0b043a28739045525862a188c50cc1247e1e78faa91a32c241b3444792e6111a462c5811ded2246004805f0e31039600d8011049a039242dc547181120fe24d8b62907b068c0ab483b805a0b2406a85191f3920062a0802918951fe601387e585a2178a232ce0718fa439c84c846517f51f1601a804f073601ea3d9c545079e16ba3cac545156d10d688e88ec80ff1ecc0e9807f08691e0629d903507261fe23adc53b072601145e541038c7e199207dc0fb020515ae5628ba50e6e14542b547458fe63ab2381c5370ada3f3c766470185063afa0e4c6b30cc2407c0e446e988a239d44b545db9f123c5a238c8fb08e21f144b0447188e22892071c0e30bb519ae0108239055517ae357905e8bcf010c5e542278a7e089a2c4c35f06c2147c81b41659822059211ac235050909be142826f04850d1e40d81ee84b3096412985270b120d1c36045d9976e1a4a09bc6bf0d8e428c77f876e821b34c483040d58a820b2448f40478bb2288c3268ea511da09e44fc85b5067e0554317842f08ee07fc36684f509ca440406a81370f9a1f4c78287df1d2620044d885ed0b6a0cfc0ff908301a2338c78b80f520ae099c2bb8f010a6e0204031810d008d176614091768b8b452453245c1944a23b45118a1513f211bc44d45bf8cb6195c6cf44c3898a130c53d45bd85d208fa2ddc14112b630522dcce3906bd0fd638083f488f305fc7bc43e9845a086c10e8f8a82af055c46842318fa607447c1413b8bce042409d415788f20a042dc8891046226544c7846b03fe20fc41d89970da201bc3e687d30fb23c1474988010b7609e44bf83e90b6a420c4078ce31e2e14dc78e81570af61d143ad90b88b7708c44ca85b91122263c235806f0fa6200474987cd1e0a1f64368883f107609e44bf85b52106338c18181568b7309fc23cc9870b722664869830521fe2602118c7dd130e08c418589990c420c144c042318f2a1b841188bb710a2434c2ec446f81a216d42f543f589020ddc5de8aaf07e90fa6746897e846316c41f48989046226642378997050616f42df8891131a25fc468806503f63a7c387870b0f5e3c141818479101e260c4c8822d14d111be468846f112208c44cc85b107d2262458c88050e2601940fd85eb1d3e03442dd446f8462266437488d086d7034c74f836b0e1508c635886bf0cd6234423785c1131a476c118899507d2262436386b90d62120c4c8885b0f0111be8ed87030b8a263435886c70d7214ac4688231132a0fa44c4846f090626443c0d0f3028a4342237c8d107d211bc4c44703a26e20f46b5446fa1e605144c7846f1a9108c627a823111a10fa646882310f020fa22dcc30b130d0fa64cc86bf11a2433c118c995046216e44cc4231932a08c44628996846311dc381889100de1f4c1188e9307d241b22dcc5b9131d1e564cc878186161762380c3770f0117663ee8986846323440fd898d0b9225fc06885bd132e16c418584772202261c67187cd0fa615847828e931e2e203c82b80f50eb602040128043015e1c0474b830304610fa66f782030bb23a7c01280d30d9a16c43ca903b0f9a020c782878f07d2234418589870eb602bc3808e970606) (q (ReplayFast.packedGroup 6 0x76c335499183b626421e0c1db078123460ed88d08393076c0e440fb83b603ea223c1db088d25860ed8960972b076c8a8467d83b619f25c8c1db20a507160ed81c496fb076c87c480383b6200a073c1db01cd0aee0ed82ba8877076c21d409983b60262049c1db01252dce0ed8cfc96e3076c7d6437383b60dca59fc1db167d2dae0ed8b9c84db076c1364b5f83b6318a5a8c1db176104660ed81188b17076c2c54b4383b63e32584c1db1e412ae60ed8efe956f076c605438783b60e1a557c1db18ad29fe0ed8b7080a3076c028484183b62102449c1db112513b60ed84ec8a57076c29545a983b616a2330c1db0cc121d60ed887486db076c1b6487383b621ca435c1db10d521a60ed88688f27076c3c9485f83b6217a279c1db09e51e9e0ed87a68e3b076c38e46c183b61b0235dc1db0d751ace0ed86b283df076c0f74391872a0e421a3c1db068d014e0ed81b11bf206dc029485783b608fc42b81011f45291648285691205287e53f8a58930307ec7e9411d823a3d6246bcfdd11ad25a60a28d32925b187431285329233246417c892c92bb2ae458548dd833225a44ae88dd123125a6095812d15cd0a6e009829b1da9251650d8a21098212cc0ab8e8f143d23261d9914a901340247e646c3a1c23aec7b346bd87a2348235ac30514890f7e2a383651d8e0f7a19cc339067e2aa2349c5e5083e042c40445bf8b8a055a10dc5bf196d076e10d822d0486076c34990250d861ad46ac84d903b61af2459c2e30e761fec1638655084e184235ec86f1d451a4e0ed821b045a1af435a8243006a42543ff86928f97020c2bc902e8ddb36dc291908c800b05ac0d2800483d31f2c376896883b7076c02e8ba683b72ecc1cf81db0d6a1b0c6ac81e883b71ad40ed859f073e2e9a2e1c3cd0b852126343868d0d91207e2a18b431ea6198240dc43918e90fb63d98ecb07d9206632a8e068faf0e542a8470987921c2222ec45d14051c861e48ed08e1315e40418f130e123cb20a9c15502a5052e40c814b084e107473846a79a020f2470646a397c2224c5a8467da2122d7a325caaf1a4a009c651445b90de18f422d462d8b6a099a309cab70a3e2e6209cc5331df221d434c41359c5e136c68a83c3026a3dc46a683cb1c9a398c72e8e99002600d47fa8cd91b2239540b6853f021610645b941359a2a0f2c26d83c31cd604d46a68e2f1cc63ddc59b8eeb0732364472a8e5d0bca105c09c873b0ff6207470a41398a7a43c209ac3cb09b60f0c09a86130c96364429e81390f81184e7318e5519b23bac6c341358796136c1e18613026a38bc7318e5d1caa0e64775835e826b184c212816d0796136c7318e55093a36441ea862d021204d2309c3c30c26192e0cd8e2f07323972309c41f021605b43168d908b873bac1b3801100263eea1bac7350e761bac3fd83750a2e207a26dc4db0c2636441e1803918be192c72e8eef196a0e341cc867d1a9a06f48b38b570222170a33eccd921f638ba325c613218e39ac6c8864b1a9a1094017913108a238547358edb0e761fec8b486108c9706f462f90068c27390c1e28e628947128c27084930dae1a8a251c68d0d0e128c35945fd8376206c5ce45c391262fca09cc73b0ff61cf401782d10bca04e430944db89b634520aec52d02b9135600f84d48a6300744c04479897611e20f1c1e30cf909b60eb826c81fb078c07e451d83c6212212ac6db04a907f646484f503f911160fc8dc887cf01e46f940e18b86038204bc283012d0f7601b80bf036e078c4a243b788a23caa0aec53102b90a8600f8bec84db079c222425783c6401a12ac6791165087e069817f074a06ac390878f0f7a0f9c35387d682470efc61183b880b7025c2c2821f0b5a048c342805b0db638143ee8284824716b42c2821f1e8e016e656805b0b5a161410f8123217e123a0b1cd911832360a091c09709b21d3436d805b02460a14855826d0d65048e26c825680b7161402d89b104a9016e1e784d90e9a025c1428cad09b2025c1cc8359202e07640eb874d043e09340918021046a016a091c4d9195a0edc80b81d703aa1b6c24084870b5a3ea4855820d028a058c091826d0bf9058e04b82a10c4e058a12bc67b183a33a45848b94841b006c8858eb6812f14741eb809700ea01e428e80ff04f6026c5c840dd8cd237ea04bc585012e09ec06e8fd90a3a392c325913305ee1d8a06ec27b0b0a095c00d80dd16d6147404b864b043e416c1538b7d041a0f747544b7d8a52199c4934b6b8a3a087c2d691d30b0a087c13d82571fb2416c00b801b16d6408258cc0791b4d14762a2851c812f09ec58c8079012e2eb25b5cd810a6608ec15340979632161412b80970c96006c85586d7020632848c680fa96333f6433d8b190c963cec5be8b6b1632161412b8017175a2ef460d915e977b161412b809701363df4823821f0b5a473c1cc848d146e0f5482d4bad89262df658c8aa696d72c64553864b1fb2040c121823b0a8a161410f8533053a45ea58cc58504ae00443f3464b8c9601e42a185850a3a03fc348827b04ae026c584c0111721192e5848543215614745b5864a9613150c28e90ab04da416c2fd864b89da090a2e5c6db0902192a2bfc57f0b952b3e7018364956300d41cf807a955f00a40178c98909b0e5466547f9883e1fe240cc14b1aad204e7918d710b21) (ReplayFast.packedGroup 6 0x38a08dcbb5072a318208bcc450de62fd2071c11b17ae01b45f38117062a316c0d2836f1c4e2f5c62d81a506de13ac27384e901c60ddc4ef89dd090206521bbcbd718b6069403684e709d20fd46ef89d313de31141e5819518d2393464f87b281c70694036854709d613a427289e113e20ddc61988e506ce00d45da8bf513d2038c09787830e7e2c34630436f80da151c27584e709d213941b7835900b6278442189f313e20ec41be8dca86df13ac27384e51392273c26689cc862b0c541e183cd07ae311463483a90f1a1cfc204431580da151c5f38e99075e389c0098015006a31545da8cd1189e17e42e18d9718ea311479a819500da13ac2728b770d220f24634411783322f5c036836f18aa2b2c5da83ff18b60c547268bf5186631846558116862b0f0c18a87c30f921de439f84f118d210265628bf487ff137c1d7c06d15962ed45f38e4d17ea3184619853b06eb01145f5436f97ce2f5c03684e709ca0dbc62d8375176a334462785c30d2231146348a8709be3ea41e48b8086eb01b401a84df1d310dbe5f3836f176a31845fa83750e6a0b8a1bac06d0dd633b407b8c3286df11442588e8b17ce108c272816d12dd046e5eb806d02363dc46188fb707860e645da8c6118aa00941b78c5b17ea0dd40a28199062a10dc3e4437589d2139415682290e7a196c0b987bb08fd0dbe0368f71078600ec2a390e31e7e31a462283a70f1a1cfc81a8bf4823730cc0368f7107863184676877f0efa1f1c3c483a9188a0f3462d811b18550c5627384e50995046e27384e50352132a08bcced01c62eea07ec789074d038e27584e906dd01b6636811717ae01b4071803907b20d845fa8c61023603f45f3411b89d6109462a8cb507322ed46198c711a3903f608b8bd701c601b463680fd164e313a07ec41f062a2f9a071cc6d01c6313c1ff879b101617945fa881d1855038e036811717ae0f6401c84eb09ce13a427285c306ce0d8429280fd170e2e4c5c7840901c503f6036811717ae0f6401c8c6106c231b427584e901fa2e1424081dd1712315207ecec307b200e41b083f502e21044268849f0236083c279406d98b610841d78c6918da045c5eb84eb09d200e40368be701fa0d845fa82d118c211ec62a8cb507322ed46198d1d008a0dd223dc51108f630cc1cd8bb481fb0f0c1e880fc80db045c5eb8c5b084231b433f8c5518c2144423d806d18662ed4627839b204a0f0c3cf40fd99923112036c511186611ec5da839b21ba013c28f8525198a01b407e447b8ca613a4272839508f61ee43db87e9101a209a33fc421075e31a4636811717ae3184376867f189d1bb6274879f07fe0f0c3ce8cb503361dec5da8399213230ca210c3af18d231b408b8bd7083610842138c4f18aa2f9c33fcbf50cfe2ed46848cb5017606c40db87a7156119fe63080290dda2cdc1c68399186633b42b88783055a19fa376c02907860f44622831d8af2101208bcc6d075e31a438f8c5b17ea0f2c08b8be7084e06943e082d115a5045e18e8c550f42313c08b8c33098f0e64376431d8842131c3e4873f0639045e3d08c4f09d6045c630878b17691c7e63683af18d21e8462785c30e3e31123d0c71f188a247c62d87a118aa105c1ff87a50e7e2fd418ec31d1855247e1e5879e8f430f343d0471f89d61c7a3d0ccb518c2066c5da8bf5071a0e6481a8c3718651c7e29e8e9a822f045c1e584e709ca34248118199055a132c38f8f728f1731c481a460d810613ac27383c7199e2aa2288c4e909ca0e3c3298a3519d9131e1e584c6875f247c1c690c118da0ebc1cf839917ae31845da8c3319da1e0c3be873f0f1213c48648be71a3a2fd2278c3c3079e0ea462243af923e430463684e709ca2f5c62a83af07860f3c1eb8359188a316c1d484210f161e843e383ff155213246278bff17cd0ebe62a90c117ae247c63684f1188a020c5598657071a13ac27384e909ca11ec3da87b70ef220341d785110a321832559c42521922f9a278cc550a8a247c63684e709d213942c187b30db2007c63084f10ca62acc547819507720ddc5cd4ab38a8a16e2554c4e709ca0f1c670491f923e4304636854517ae3114554909b18b52aa627384e5078e0ea43c587c71b6e2f9c2138ce08e3f1cfc3e446f389d61bcc691878c813b205c04e44d1881a10442688bf282eb01944c0871f02e9190e32185a882e305c42064aa189b639a254bd04b0509279e0cd895486b719545e0835a92630e8c7c9490f921e24c417c891c928330b453f490f860a279a398cde312dd157e398890f0abe0c1417f8a9721fe2a82398c55f121e0c2c559455f84fe09ec55444058a7e1012192cffb0abe04e202dc4d9064a016a19ac2710509016e398805b09b21b6c19a85048e63016c5d68fc9003e136489e86db050a09c411b885f1df213b434c414b973a052c3988d508f63007c31187b092570e7c84845c7850a171c56c405b975a3f2400f84d9227a1b6c34d89411256428c142850b046e07646018ad90f8a016a4f3c2ff15750c86773832102fa279a5d6c5ad09b2151c34d4ba795ae0a121b6c36d089d2e760a58d571aa2106c6a94b99961a00a461245cb873e369a0edc1db0b95128e0ed84a28d47076c351413983b604e240fc1db103d17f60ed85fc8c2f076c30b437f83b60dfa2e9c1db0ba52dee0ed8b7a8cd7))) (q (q (ReplayFast.packedGroup 6 0x3ddc77e40b7836a02dc0588e91112501d60d8850300060b5c16a86870d1a06cc35982ed038901c60d88503003e000c149850700e201d417380db020b1a1c34686b281b70b744f18b3e80eb06c400f85030526141c038820705ea079c77e814113b20412038c1b1040e01c414885eb21de06fc6b98075102d01c606d815f03de01c440b4507836a02dc0588a5b1d222102281c01f040e061c34d8ffb0c3a466427982f505e643bc0e38bbf016e19aa279c01f02be310a220c239088113c62818909153913ae0e4814886d705540fd806506d50d6e2a7835a89d3194c01782d10f822f4439d85170ff61e8a273c41b12d9012e024804b16e113968ce871489a321446ee82428997285435a88f489731adc31e8b7c87bb42441d7903d00920f721bbc8b106ee22721f3ce171af234048768e0c868700bc3f24335991a3334652876719bd0c661588c59010d0ae6391847e855717ec13bc6270c7e37aa139c8e911b60c1c46a426b848609f46ee423d8c8e14c2074c0e90c4a00dc50740e98bf608840748f531cfd03a611e868d01d108f601b9019047a41fc0e342599d2a01ba11ec23d017a02d47fd8037044209644ad876284b300dc821423d847a3ffc7d2808f1d9e26c4142423d9ff617ec8778f6f047a023c8588253002609a417a82aa847b1dbc7fd85fb20322e9c81940e983923bc411e80370d0e41fc3599019050a03a4884826b04b2413c3b14259806e406414280e909be07247d48c2704e6192412c42738bf60aac0098e9884d700dc2fd862709be3ffc126829704d2090c7748e2681d317ec01b86270d0e137c0e48c110f5a03a48198e9d006226c2074c4df0442260c17482eb01c22dac13580e90776322212cc6e9091a2de47ab423d8bf61ac4054823c83931a4434586850a8603ec35985a922e209640e381c90bf643bc03f8fed1e520a120e4c1c9006e1a1434580fb0d2209ec2a186b3000616a48b8907b003e06245c6880283931a1434580fb0b520724342868b01f61acc2a1803700fe187413c8de914210966342868b01f61acc2d4854322e200dc05d80b5017a096480c8ed5050a01fc30e892684b317ec11ec07f0393138c14240fb81f600dc00f8c6b036340643b140fb8d22059201bc61f006e1a1400f80fb0b4231dc2d440fb806e007c34286910dae03ec359862302cb430486481c681f700dc34886190c3e188403f86d5040e45c405d8db500762a7a054c01f1ea501fe12e831916e900de30c861f0c421b5c00f80370cf63ffc03f865f039219b45ba900522ea1b5441682070cf901fe36b80371fee137c7ff90450cf6188403f808f03763b3c80286b310a2090c31d8da104e60d0a03fc037208a18847ff867b00fe3a244169005188d01fe01b818b21021b5c7ff801f0c3e37ac6b88c77049e178436a40378dae3bc47d4803700fe36d405486211d6237ac31f90a900ae0ae425c40a98dae188430f8619203200dc03f81c70d0e007c0e48b751ea60a148408189102d01fe05480372032007c30f8621105a096403f876f07823a0c7b88c3107ce34ec58d407f8c3e01fa054c61f1ff601fe26f8f76806f007c30f86d700fe06f434c83c10362188401b824112fe03ea01bc1b7006e188418a8243046e21ac07c86d480ff01fc120807f0152406400f861f062a09bc142917f066a08d411b83c107d2137c5b5863d02c902a630c8621040e03e45a8827b04ee09ec05880b7040e197c11e8ed50ede06d405442778dae37ac7918ffb0c7e06d4557423d803e187c31086d70cbe07243608687047a070a03fc24300fe03fc30c861f0996134426f876f177e09dc18a86d489a3007c6b580ff20323b3c04583150b8d132e07f801f0a4e19dc1e084df1d9e183c0708a390da901fe00f861f213e2fe4134808f0a4e0f0412184df1d9d01b6036807e899301b47dc44a980da1aaa24fc06d200111fe036872c88fb01b439741d380da074a23dc06d0de910de036872a884301b43f0441580da1f7a204c46710ee015a200c61d0c4a301a1ffc0351d310fd636b85d88763460c50b43af809640f21d4c14909250e9e5db8f3a81f72f14019902300f6044407d437d88a219a443743778606220218ac3150dbe007c30c861f1ea6178218ac01f01fb03f430c85a10d0a207a07ecbb70b5218e431d8ee280db03f4619831500da3152071c2c702d6042c20e909280db038c036803906df0e647eb431581fa30cc1b780e300da13a427290c70a8e00e462d8423062a0e341cd8bb502da11f43da8367218233943bc83c318d20e9c622436f97ce0ddc07181b706de00dc03684e709d2307c8638fb721d63dc41e88bb518b631146348c4f028a0f0c20a840118c20ab439a8b0d17e90dde071806d06ee2f9405a8f7086ef0dbc071803708a201b41bb8c1f218e151c6188ce50a0e2e2c00f8d2903210dde1b780e3006e06c40de801f00a6422c071806d0a8e30c467290b509522e2a1b7cc3301fb03f418ac06d0a8e302407140fd81c600e40368547071a318467690c11d3233943be8c69078603f4622411b8a861a2c2d2852b0a65045e7a88a6a81c72f5c03680e3071a30c42a3831517ce318484a8365176a046c5fa801307263154619881b189e0dbc62d909b079a045c634436f883a06941e184e709ca18342648c450f920f3c39f8ac518d10c5603685471fca) (ReplayFast.packedGroup 6 0x1a440da81b7013213646104099836e06ec43981b505ee026424786490ec506ee17b8691226e000c75241b78d2219a46aa81bb050606d4347887501b20bdc04b8691036e19244ac828301b238447309169058a290c4978a248377151414183d70b5d06de13d81b6836b0a0c0da82f70d2219a42a281bb07ae45c20ddc28301b209b44a58097003e1a242c9887304f606dc3248c6b12d62d3c0de8e1103761bfa0dec8151c2106ee4b58fe9022106de4a582830962164c3b5840f205613c20dac3d7036a01e414180d9003e1a3c2708c1b218215143d991c7102e12bc21d88d0836b2aac17b869121c60b7475240998d220a0c3fb913710e618f436b868910a20bdc04b80d904f6026455584e1179a015c60a8d5d1425026614180d902ae263c38088730d22164c51481b5041e25dc04c845507e62c7c2db82ff145627ec5168efb145d06d622d90b31fd227fc4fd82ff11d5064631a806e82c3093c142413b95fa25a208fc9f91442226c6718a228223446c50640c783d62b12061c11f2299014601c8e9900a232d4061405180a20b74864869c8183352c7298cd71cc61d5c73340518072031c060892b00a1031e07f805180a200e474c80c680a3031407f805101222a9a028c2ad0122014417780eb20dd030e01c80c7018606dc61e886b022203e40f140c3818e014485d8523012200e409d8413003600640e180c28277014485d85211dda3f2c04880c7177e096c5cb8e7715ce2be45788e411f5212d2063c09100a20bbc0638145018a03ac73b8b9715fe38b2063d0bb0a4605c4209843d17e6047c449409180720bbc74c8091018e031407582dd172e454c4e140918072024401c8fcb00a23a648148ec31d8214842928161216206f45cb864b036a06ec0cc8eed0a6a17f412d8f2705ba2d4417c8347032204ea1a3c3b11c8d0be61d88d3e83232e5c20f83b11c7905860da80b1112605847d4848d011b17ac3324051811a135c028409183ce1a8a028c0c5007202345f0808d00723b045f8810101f2149476183470486014401080911b99031e0a18b571a160444449408d811a0bbc85d8523018e08f454340c7831a03e408080b1068e3c1c7868864811b00e45a380c5018e46547bf80f90202023425681910c020d1a09dc57d027637da179c3931a990bbe1cc8fab05e60bbc72b839903350bce1cc84390b110bbe1cc835f0a3e0d8400783890872066c7268e590732066c1af851f06c2003c1c484391c1e0e640cd8b3706be147c1b0800f071210e46a38e4d07323f2c0cd8b3706be147c1b0800f071210e421f80110a421e142c98d0f0e1238f41f583bf05de394c1b9899309450bbe2c984b10d350bb601782cd21b50bae85e851f21990a86342868b10be046a14bc2c90b750a4e334824c84db09b44ce8d4084db151400f83a104da32ec2ee83d710e6156413e834517c6090a136c26d00b6471a136cd550a1a0a1413686db0d221412136cd550f663aac00f81490dc214040ee86630a561614784424d8d222a6a11ec0390d7907f6059808f0116171a0e2c02919b506fe06880f51e723fc20d9cba91d9906c6342868b0d65057e53a88f9061629220a0c20103f623ca09bcc8711f103ee7288e61083e3522038c071006e03ec00f866501fa18aa07dc071006e03ec08186650c72036436a8137182a3ffc8228297049a3ba44d84137826e01c406c8fa9203207f401b86650c7218a43348451176e1b5c65081030862102c3688f3b096213ec3e887af0282243c0af830505f223ba0afcabd02be244c55f818782aa2ca20afc2ff0c6e24820a0c867157a2ad4568863715a904de03880370dae3d7a06cc071006e199431c8bb70dae328406c813709ae3a3c543818d07ea09b42e986c4826f01c436b80370206199431c820704f605040af80fb00f21ca43348451226e2edc65080d920323ea409b837b09a1057e7ff8b7321b104de2188137096a12fc51e9120826f102c09b85930bd5050613d820700e200dc3348451226e2edc36b8ca10206036480c8fa917b23d7c79d8593012e02642588fff05ca1c0409bc13709ee1eac58a873112660bfc58e8aa3164a1e4458341378b6a16cc27f855e81f701c401b8669006e1b5c7d48c2081b301c406c85a5006e16b406dc01f1e8d036626f8071006e0fd203ac01f0b5631ac8bf8ac080e306c403890191d4a137c80c801f173e02dc640900922fa41ec05a8e87038e2c4c17982f522b20b4c8bf85a322a901c6038801f036240647d48a0f00ea135c37480d9050a45fc5818b11091a036c07d86250d0e1a34074823d088237e416a40fba0320a1458884d7160610348bf85eb20d22b5c61382ad1b76397c7308e511c7e14f42bc8e610bca0d5410b8e5d22d2153c75e860481b701c406c84eb1f55036603a8a0f003e06c436c80d901b61a242d085a71899036e50780d91cfd01d680c81b1016e283c0388075050a1b6406c86b30cea059405b801f0d3603a431282f1047604e206cc5dd01b101d605b8c8104fa04dc03a40b79ff603ec5ee4075a1ea2b5c0eb81e71d0e14747b74071a0323a940d88071039201d405b8b0905da036a05bc01f040e061c5ee8c8114b6071c0a082a080eb01c40e481b102b601d45ee84f305e901d603881b103922c2416b82eb13c63a145034071803e06c42818071016e01d417882ef21ae)) (q (ReplayFast.packedGroup 6 0x288c2858a8914fa075c0bf812d097612640d683f30dfd0ac6481874315220c2c1948a5283bb091c53e410d920601c40ab810d14460ac417e81dd0886294a0eeca2303ba2a3453e8f6105fe29048a08a3283bb288c31081dc85fb0bf45468a9108371f741a7c30b14a50bf654882b1021a288c0ab84f514fa130409687990f9e1c8c1858a530dba0c0c51986a914d20bdc1a78a41115e07540be81ab14da0bf413c8a890cf2134c7cf80e70e210bf624a8f691d8a0f5475d839909250ac6324863d146604ee1818a90821b0ab408686490c7a0bf2086c2fb146629a411d830514a60c2454886dd055a007c1208eb110f221dc1588ca914be04ec08688710582058a205ca5307ce288c37f840b226a38da205c1df12060fce18582ff15223c0c51943f1837a29b214fc37d142d0a7613c8a0484eb389c7d5825484cb203c3a7826483a30a7c0e88732848f11e43528186843b01e440b8dd100b2087406f88c90a5a091c653801b1f2a0a7413a8c5c816f02dc01b8ba287d3006c88943e78666055a0a5cc9d0295058604f816081230f6404842398d1608e21a1c41b0685061e22c818686d7118c1b543dd8a7220620aec64102b90bae1cd82ea81d3072407440d98506036214dc01b05350ee62a3914e83b7121c0ed4221844219aa1dbc3c921d90ec61a88554875f12c4226421f897a087a1c5c53b06250a5e61782e283db0a5c0f68cf4871306f4458437d837a226a183c48704d90bce01d8b7a85c3120413640998132177c2ee854504fa43241b390bb001e004c01a824319e637747b286890d0a0b540e3c1c714ad081e1798d3683c7071c25240998a8a3ddc0f185451836026410382938392055c66383ee840f299c54d41e383c60264348829283c7432417785cb003e15143fb87b316b20b840dd8a070486078c10342e185c2151460d9171168618f400f88c512c21ecc3fb90c918a22e5c73b82dd15cd0b863d985450132007c17787f716b2172c12181e322fe0c0204cc2e12192014458c88172102055c04c83ee85c32c64864809d91ae23da00ec01d00360044839807901390ad616382c11a650ac61f4866484ef034403787cd1e0a2c14316420ba20a3e84492830712f9081e585895d123107be4748305138d07b615a8cee83cf1b5c31186b2831b00dc0a2418b8dae2d8c25c83e91941062636786cb14a5058609284b1034a112a061ca85120a22c42368a6106d629d2024c53f0ad5011e061804700920e6c1cf8e1104824304680838d1c2a35e4704837b1b5600b417c91d91c320d1c6f4414782de25c2061cd3300920e6c1cf838d1c220dec70a8d791c120b1c017912481773e6c5e7404780920e6c1cf8079006a01cc12080471d320d9c3348911017614840618b4b1449030e05d89110cd20e3400f82ad05ae0a6408a80c3028e25448058bd512521ac48358f9712be0ee43538e16828f19a489140c38aa638744fb8d7a808f011c29480c300b6051c35f876f09a60edc70841478c8a25ac70840c39ae2445a023c0470186051c6be8e211b5e382c6f2853f05620b8427741479c220e340a38d7f1abe35dc6b485370fb60b843a041479c220e340a38da91b4a153432d82b113ed051e708838d003e051c156908b105a051453c8b5b00ad051e2a7837b13ed030e1c68771166620c43348911016a030c6d68e1d1af6262468140c396b6448a023cd33008e0ab470880c300b6448a061c38d0c9a2d5470a4047817634cc1ab801f008e35c47918d3b1d62051c656818901860e242fd82a50a6605843c341899792454a0a3c94304ed030e2188abd1c22117c2294047803e189c8a7901f0bf6016c2238389008d02ee3348911130d012684a8049176e00d41b285210a3e1ffc4cd40498092425416e8b9710c62892024c035212a0124026c2990289012601a8361009202ec1ee4049806a0d841e187ff0092081c0c483cd009a079c3c982ad07cd013601a8361009206241e683c30ffe425415d81151aea0f9a024c38b075e00d403d8049167e425402681ef0416030c1b083c312220df470f8d03107635ea061c03500f607b4680404da12a00d41b2852306c2062403d804d218a051c84887c51d0e007c0c580c3182a3244861848e8187063401a83650a46030c2248035212a2b3c488846d1516386a0c4c01f031241ea1c5c0350ffe385a0f6c39f166e34a40f68519073e00d43ff83c31af23e6470b43899a660b1c1598d6886f7196c70a43738cb644921b1c0250a6e1f2a1a3c03b0ee10be61648655224900fe01f8041093d096e23e875304c9083e54b8f2f03b21ecc1f841eb8a5e14942d741e384fe09e40f185570afd078e2a2827903c6087436e81eb2136083c12d868504723774007836284b71b7443e86971cf6180c2e0423990be13b2107c23906bd07ae13c81e320321b7479781d503d61a441eb824d0ab6003c3f341eb843a07ac10782398b4a188c0d88c0e841f306c5f141eb82921a1442f86c909da215c8ad8f7107dd078e36e823b03c6148424581bb047608e40f185830b4a1b747b6838b03d609043ee84dc83d7406406287dd08da12447b5846083c715fc10e81e30a8a3be20f1c21d0dba151462641c383ae079c7438b7a837b029c0ab41bb803e1a240dd85a70b42190a0ddc0990d222ab4348810281cb006c07282a8836f17741a240998d1e) (ReplayFast.packedGroup 6 0xd3e5cb8e331c520bc42f14329805214ec5cb82290e6e1bbc63e850f0caa38ca170c2e10a8a0d9c00a80130db216842ee8b9116be19e455b42e19f56000c2a2836700260b82002c5cb21920bbc0288545048600141b38fab001e004c001832905c31fdc20882e1090a0ea2194c5450bbe09f42ee8cf3172219e46ee40058a760ca416588010caa1cf439d87370e361fec37784e707ba34e4683842700090ca66a8853b0596038c0b58e35064f0e4c5cc431185fe356c73987f91cf90bfe17f83c71a3633ac1a18d1e85ff393c6a283431c910bf600f84010542083a178c9991c510a7633491691aea2892010cddd004200d4121429ba0063d1416b4273997a326441e8c8a8493097412441ef9b3609cc18481ee8497341471883c91c4905ee13c8ea482eb007c01c880882ab07840ec90890955054e64d8cda81eb1f7453d88a9021a1f7480c815701ea0a7437186d111f60cfc068840914ee218442e806f1e0205f431a8a3a81eb043447d88a901ea18f463d8279140a054c228906482a7034403787d31d26260452c40f591521f7447d901903d60434178815501ea269c470806f0f9a3c1417d89af04f20a6c50240f58fba406447d81eb11520bc40aa9153021a0a7436888fb0c9a0cfc2da80d101ea1d54402880f1e2e0a6c2eb871502a615ec29b854f05fa117c780817502f605f4125856f0dde1d2a17ecb2105f62bda07ac0d10faa1c4c037817301e90a6e2da86e30535055647d86e3021a2bec17d8b2304f228142da81550537203c11690fc82ab2bec4f488fb05f62c8c13c8a0501a20cfc31f8b8f02aa1d540e9817d02fe2cbc5c9829b10f231d44e28dc285e3406445487dd11f607ac08682f115f60bec5918c7b14d209e45b6822d140a01947bd42f1a032055c13c8a052032051445487dd11f61b8c0868a1b025634cc198885d10c228ec2048190817700dc05d423184061284118847485b3426c34b42b98d720fac856838685630c2c47f42a5839203120cbc439032d063e0c7832a850f34946738d4d121634b2126c26d090e052210ec3d70499013e0278b7c83d71114788889683d301441d041cb9a4a34dc6a6875b1931071e327854b17a100fe2a8816d007e323a025c04b207906d607a8e9308f9061616e8a2482cb00a481a85e706221cd418191be82bb14fc143401d982a0a92001c16500f216b42d280030e52188c7a389410362155c1214003803a09fc001401d836a059403c88fc800705942d285ad036a2a9c03c80970b26252c0c283a10e520f3c1ed83591ba200740ae896b0006408410e8f66800707a4493800305c905761ac815d198106160da8aa7091a007c0c281cb0732071a0f4c28303d2103c59a876a839712340b281cb06b23b1460f82d9124d072e0b2807905620f520e3c1650b4a16b451b83db1ba106160da8aa7091a05942d285ad003e1a1434581cb0c4e17ec67b416582ca3dc40da81c9218212920b2c28303d606d43fb807902ca15141d085af132e160c13d90c106ce205c00982431efa104c3614165850606d455387f700f2059436b913719422edc15c8583094e314406c81850dae01e469481c685730a0c0f58165183615144a041c784f613420b2c16501b205140e34185830a03020e3c1b52182071a0b2c27f036a2a9c2468f5702ca055c2618e131cc6399c3b186551c450ac614190c10f66205c19341cb80062adc246419787060e142948cfa82770454824410d8276043481282b0821b065c48181cb14a60434867863f221d0ac60c381990276077445783f1018a240c53e812d14be019459b8c8283bb240c0e58a53060a288c0e5870121fe065a0e5c7dd021b04ec536818714fa13140cc8a8d05fa09fc546813b14da061c53e84c5120604b40868a8308b207cc0cc88af07e213e43e787d30e463a4c77981aa832f04ec536818714fa1314481812d03e604345418a910616294c0cb8a8d08ba0c243e7830314461c8c51986a9148205f40d582f7115d065e548841b1205061e0388156827729f40c382b1151a065c3268903021a007c1858309091a294c51186dd03961d9433c815702761a5c34c89bb146618742768c6b05a60bc20e5c903032e0434541830b14a61934158848d030e2a3422f8a8903960fec2598a411cde2d7443e4187821a2a0c0cb862f12060ac4546845f03fe12c42698a0314fa2a243e887af030d065e0868a8312060ac4546845f02aa2a4417f86e30652055c0ee8a41032e12c42698a7d151205fc24c8f4f0fa21f343d787bd048d065e33d81571206043454186970c42186453e90f3028a065c2068c6f15110776548832902ae0bfc371810d1506240c1588a8d08be05540be81dd0572288c310834f14fa126454484d322750ae6194815702fa0cec17f810d1506240c1588a8d03fe0554198827f04f222bc5058a7d01a2130415c8f1a83bb0ca40ab890305622a340ee8a2308d629f20eeca910652055c0be833b05fe1b8c0868a8312060ac4546845f03fe055417b82050c4222bc0ea834f09f620a43e887cd01a61ebc3de8a731f3e0774544434f896212dc34b867915110ca680c82ff80e20ac4546815705fa130453e42fd94a60434541890308be102c7a142b18562297c481900f227a0d3c54842b1821a2a0c481815508c60ac40ab8fc90db6136489e88af14a60dac5398305099a)))) (q (q (ReplayFast.packedGroup 6 0x5468a8cf10a762b2c64582c702d603dc19387191a0a0fbc1cc909a802b33c468a810f002a0ab409d8ed6802b345468c81e5002a0bac673854d068a012a087cd1903ca0ca468785e506aa150467f81ed021e0054673804b022634041cf83991a2e089482e8c8b1a0a1cd43288029008a232c19387810dd60af47e385f503f6173c84c81830636033459d43299a3234540f28329002a339c2638d050a9a0baa194c2ad0ae23b5a175cd191a2a079489c89f683cb0e340258ce70f821cd43cd82d10a821cec3fd86931a1e0bac19484390a1207943ca8d1686531f0439d87fb05a215047a28cff07ee421a0f2c2eb0a1232d41e181e51a010bae1c6804b19ce1f0439a879b05a2150439d87fb0d26343c10a84271a26170c84d8d0d1a2e0d4c2bc83290a120bac1e18cb4865325d421c8cf91e8a153c7f38cfe85d70e340258ce7084e344c84d8d170f821cd43cd82d10a821cec3fd86931a1e170c68685790e721fcc7894015a28e0bac68c84e91a220e648a382290e761fec39a879b0a761a4c687861300290c761a78547228e14ec02e8beb071a14247eb835f00260f0c40d8d0f083a344c1e683d71a1a0c7468b40f7a28e002408583291a1e03dc64583591a2210e468a850913150d666458d1504523b743eb40f7959603dc84a8d111a0a0e341b98d14869f0d641a78c8b159605bc6884359a12614ec68a434fa13a34521a2c3991a090ca6083810b18ea343a18cc5c3079a343c71383ff08320e346458d1117f60bbc68242ff814e403217cc1f721410a4614882d484b70cfc12d4099813207260f781c90d220f6c06a83ee839307240ab41ef8392055c3488c1318620fba0dbc0a703dd001600285ab013100160db80050a8a0f0c2dc40058f2a0012175cd051a2a33c417c8d1884d70e44661838f19b1081e1c6804b040e3262002c5ab036e17742ef800507420bfa002c00510be090c77186850d91013e1ce86b3087e013a0dbc1b70b560bba0dbc3190b5617740db801f0b4e0ca480d8379068a3be417586d904d50ca60db85ab1ece0bac12143198b5606dc5b18da7048506de0db8a691fd642ba0dbc27d003e15740db90e083b714ec6d840e784e2039a0a4c54500b61b6c18c826d22e21fdc2d78c1b073e43242c081db029217fc121431980b63eaa188c49b1ecd0c1664e82da85ff16ac7d542f78b66435216dc2f702930bfc001801f0526151416d80050b4a3d1c0a442db85260b6c14e42ff85260b6c2d5800505390a4e17b80030d220a4a17bd09b1826078a14dc2d718620b5214cc0a7134505762a0815c82a30f342e1819b223d01261c6909b1c4e2b2c1e183cd0a12058c8888ba5009215e4721414f8136375a006c14f02a200320e9c17d03a508d631884208463106420b8d50841b0f0c02e8395041a0bbc12585c313cd08361e18b790b86066c72841c3879a39120dcca21060a24020c4c6d3031229520c0ce2700090456032823081bb012c089803b01ba01e417b85eb0cca1a6c00f8e7b14220b5c14c81150d3a06e44df40dd80e2012c0899103016e060406e839f048608d401d828504d2135414c894e81bb00ec06e82d7022a01c40a141818076406402641138a8a03547bb85ab21c62f740018665029103567b8805b0b4a07241a38de9030243ac8718545003e00ec14d8243073e0e6c4c881450386050c60f8449022625ac10685f0816f007c02380b701aa3dc4121829b847207242d28557125a051206ac0b701aa438c1d340d5816e000c2a28f770b56052205bc047197a35e401480b71c2a385c1c690350e6e1bbc05d80d51f7a0dec4318e110a8e3dc483f8399078637846f48e09080a15e414d40d5808e32f401485150a2e158420280d507863dc470c40bb8a6e3abc11340b785fe2ff40a280bb016d0bfe02383990c9a2cf207ac27f01e90a6e29b8b0d11960c9c89287350e7a1cdc18186eb0dfa1bbc18c846480970a6c618803b1cf62cdc1e18db70a4614d43ff82e107b20f3417f804b062233c46c88d890af2020c78987ef0fea1de43fd83ad092a3cf46c586550c090c4614d8c31007639ec17087ff166e0f6402583c3079a0bfc6db8535010e1ce43f9859d0a3215e482e86551c85012e618803b0ffe2cdc1ec83c3079a0bfc6db85230a6a345c6c98e691c8a08940418735063e1bac075804b19b60c442638f331c6210bc84c431197de0c4214dcc3100760b848718b3707b20f341b283c322d239ec06e853505fe0a6c112905d0e6a1ce428c83110ef21fcc78989291a2e391424a875c862341742f283111a1d0a6e618866905363632188d05d005a14642f284051cad0bfe7368d191c8e43b46ca42e1993a30c434d429b80760d8402d886e843b195466c41bb8a6e364a0cbc29b0ae10556001814880db01b440240fd8732065a00ac975048500162e58005002a1f9c1708022802b432402881e2800b432400282e11b2236546c587571a490016170800521920bbc0288451002903067358e55083e353200ac0c1013203f4188854506ce00540098011001e3eac00185930d121a3c50381bb0596008413e824d021a175451040fd8a8a0d9c00a87b305020b7407e8ea4818315141b38011013212c417f83ed16fe0b745cb81551289001600282e1005243241778fab071a000c19485cd069e0b842e590c9172e0304892864d0439) (q (ReplayFast.packedGroup 6 0x14dc08882ef198615342b787ed0e7e2b14651411199ba087433480dd01b2355464c88d7107a23a44a988f7225e25ea087c09b195d03f616086f8817701c40a240b184ae2e54058805303d102566148668810f0a0c0ee407b84fe24e2030c003182500c600f80311d6a063a024c0051bcd00f61918868805f09f4002802f1cd200f4024810f005e36440028e690b9a3f541608e14809300140178e6909b600140178e6905060f2c11e8d14807b01240029103005e36440028e690a7e1b6475c85e104fa0a0c00f803d1c2a19cc1608739113627e450c87f3040601ec04a4049850200bc13e8e6300c20a0c0028cb9005e3644734853f0092057c7529071055a021c39c87f300f604440a08095837e17bc06b407b800a00bc73485cd07462a847684049800a1b942f08cb90c56007c2e6864d209a37c443d90cf0682132c8d390c70091018600f800514a23a0485b81b8805f09f40ed803f005e02ec2e68061005a089c0ed803f005e0f2c03080050226025487887370dde01ec2e685150af615b46578dd5071a1e0410640bb80c2076c01f8005022643c439c87f3005e17342cd4095800a18ac04a871d18750256030802f0b9a01ec05d809b012902b613591b2812b01842e68005022600bc01f90f10e721fcc390807b199602b43c080951c4902b64268e3e812b173417783c30b3501866bc81db007e018469281a3000a01ec6518025005e044c2e6809502c60e546c682ef078606cc4f28d65214a362204acd7903b600fc0308d250346001403d8ca3004a00bc08985cd024a05ac0d989e51d4e35946c480551ac101860c18005005e044c2e6804b071a166c3f886ef18fa143c6c18399033900be0028d93000a00bc030816d19b50186017800503ca0e7c565824100962fbc5cb8b2d1b7d00be00281e50a7617341c6804b1a9e00bc0308cdb15960904736835b1b7d0186002853b071a012c04a873d0e0e353c16381e500ba05ac88880ad00c200fa056c005071a012c6a780fd03c9018617783c3005e053c0d28e65079a391405680610376042c08481a083770f0c0a781a51cca146c0e140fd8a7606ec07e8dbe82db00a40f2853b000a173420387810e6e38c437783991872012c6df816d1a9d07960028e5f03b601ec66d803f0a76173465987ed0e7e43c20edc005127d05b600281131b2605b41ba8e3082db0e640b641bb80ba0e3488891271cae024442d8e65068639b207ec00500ba009c2e6854f03760e34888809110b6399473682d10686076c72b864d01fa10e465c84888377153c2e682968343395c8948dfe833b196c6c64183878605be7b880dc824b05ac09283c3007e0094002811304fa1734753816f0fd61fb438d86fd0e7e0cdc03580010012029c20381331ac2360c1568b971da643841778547055505be1e18005022617342878c7d02de360c32d82ef1b1905be089803f1796323c05382c7112102ee01f8ac50e6e1bbc39c87f30e6a1bac29f802d0176166c2cb8cd9078604d426d85150af601141b883e11bad05b60028281192e34f449c414fa0b21c62089c53b037502566c98c491a9d01ee04a838d000a18ac14180350226320403d4113800a18ac85786df1ab1043e2bc857b029e390a04ac0050c5602541cf8acb0502413449c4095821e044c1d18035000a18ac02e827d0506007c43d828112720e6c08890711d4a1d8c0a0895b037e0254765815e82270f0c00285cd007e2a847ed853b005a101c39b86ef0a1e31f432d824b05de2de2087c27d007e044c00285cd021e36447348ba50af2026c721410f82da14ec01684070e721cdc3f986ef187215b428a8599021d05b66c9853702de1fc43778c3902d905be6c98ed101363622089c0050b9a00fc0b7802d1b22044c6b2416f82de35946ec8dd70a76101c5d58ba482df044c6c890271cd1044e0898d930e06153c0b6c2411ac1044e29d90f10e721cdc3f986ef1d9a30e4087c2411b7d013e15c804e81ef188450d403f81c6339c00a8d11007e346467887c11dae109439d87fb0cae184201fccf101c6339c68a803f022603dc087411399e2038c67382cd1a01043e0878d1701c6339c8a380151a2208a41a787350e7a106421187790dfa42547eb8e271a1e344c645801307860f341ca85511b2e34340038768821f038c67380151a22426c68982c7084603dc1a7403f99e2345429d854701c6339c8a380151a220e3401f800505b6000c32d816f058e0c4c5e8882f01ee0d242a48cf9069e10648bf89b91a1d00fe1c68d1719e2345429d80e319ce451c00a8d1117a63404166822501ee1cf439c834f0dfa1fcc20c84231a1e344c2e18d0d0af216741e183ff19160d640b691a9112206840ce803e81c70054688804b022634041c68d1701c63dc41a383c319fe33c429f82b7044a1ce43f9859d0a2a345432d89f681c7346468082c5002a344432b804b071a33c482e851713ee345200ac01501c634041a38cff00960e641578f711a2a34142a6839f1916044c02d8071021e12345fe8144821f345c1c6842f212e1e0c39f808719e1038e6738015159634546458cf10a76038c682850906e9038e673801506de004c40d8d0f02160bbc1e18399021e345c68a8cf10a762b2c6459147058e0b8c0b580e3213a0c7439a873d1a26001c02187790dfa0c6467c8d0d192e15e41d5410f99ce) (ReplayFast.packedGroup 6 0x143348154857b150c82142bb972e45b215cc0dd07ae0b8406e83d72182078a143cf1f00dd09fe13f8a6e81bb430414380dd007e0ae40388b97140e09ea143c2870d220ae686481e2839f208c0e790408237001430c86850236083a15bc5f70d023b7a0c2c66903090abe19f80d1086d09ae3b7826a85573ea406242a598e644ac6994031944230144fc4003800600c2150c0030b8d008600182fc803f007c010429f803e34d214bc00306ed07ae00181ea849b000c126428780060a92142c01f07d10a0e00f892c83cf007c0f340c38006030a13fc003071109f6001837c84f7000c14f411f8006047a137c01f0541083e001820e81d3000c0744075800601d2135c01f0649046e00f811a822f000c08b426780062e9a131c01f0801098600183a8847b000c2df4229803e37e2029c01f00a504e600f81388247007c0914227803e0dfa112c00322fd087600188ce8427007c1e0420d800609ba0f8c0030f8907b600185c483d3007c33341e5800611120eec01f22b9076e00190c483a7000c4f541cd800609820e5c01f1d91070e00184028383000c87b41bf800641d20ddc01f076506e60018fa28367007c78741af803e29fa0d4c00317ed06860018888833b007c30d418f803e31da0c5c00316dd060e001888e8303000c442416d803e301a0b1c0032059057e0018f4082a7007c77c415180063ad205fc003017d031600180c4829f000c14241378006084a09ac0031119049600188ba8243000c45a4119800622fa087c0031105041e00188a88203000c44d40ff800622b207ec003110103e600188a081d7000c45840df8006227a06cc0031131032600188a6818f000c45140b980062252059c003118d02c600188cc8157000c45c409d8006230204dc0031155025e00188b6812b000c4454091800621fa047c003110d021e00188a48107000c45e407b8676074a03cc53b0a6e35fa034c02f0219019e42782dc80c3243c47d8b0f05f62b4202cc9c1135901362f485ed082900f64c7815680070134043807904f600f446b800300d2018402882ef007e019c0b5805919b2027404a83cb071a15a40a88cd680cf01e40758c991a9a349488c8d3680c3013403c827b048600f446b800301d60f0c02c8c991a9a349488c8d3721c20e6441f8d3101be018401c8101016604647d7406181d600fc143805500f50166001807901d605ac66c8ca300b200fc485810f012901660b5809d071a01e4048885b1cf222cc66e400380f203ac001809700c2060484d803f0786371c73c80ab050d00f613d88eb007a01e4121822d04fe013402c80670b26021c2da807911e61b4c4fa8751100a032c0e687d512ae1f8c48083af1e29019e01f807b11e601c401f808700f2055c41e80831f2224043b689491e0a04da02cc283007a00fc03c8243045a09fc13d804d010e03ac1d187b301ae23cc47c8ddb1e1625240ab81f11202019c0418c991a9a34940e591a90aba0164064838d03162912041c83d034a3f42033c5b51a9e3ed40d38936807b09ec475803d00e23dfa01ec1010072027c01e8079048608b413f8729010e16d403387730eda1c9c7828c8704ce07340e788f311f20b948dd80710d621ae402c8157010606bc258850b095a240425b88fe81071354478406780c200f413f808711e601c40ab8f9107ce23c4476892f17fa1d8a01ec079048608b413f827b009a021c122809700aa020c2da82631e0a1db43fe8067007203e4080808f1876149c5ef81df007a3b4c16a88ec80cf01e43258817007e025403d8067034642040ab407b81d634946a789d51a7d019e04385b500ce364c7348aed13ea0b1c1c54067807e019c6c88d89022603ac03d4067810e03ac163853f00ce23cc0038f910241025603c80eb1932328c66d8ccb058e2742041c27b11d501a603c8152809b013401f810100d203e435d904880d3013401f804b003e01e4058404d80960e3404e800301d6013473480dd1ee20d1c6c98113078637a44108007063d013613d80690096000c075804d1bae026c7218aa101060252026c06901d602040268095818e3642026c081043201a403c809f239e012c1c6809d004a00ec07583c3026a0f2c7b88dc11cc6041c15d804c80d3012c1c6809d004a03ac29b806900f70c341e485791ff101a60348007009602dc07580dd00f63dc416083c3059d01a6025838d013a02dc29b802501d603f403486fb0e0a0c3403dc04b016e00ec06c80dd02ae151c0d48d891e7e363a03cc079212a01e403d8125012901ee13f8ea5055a053c16f80b9024a09fc06c807b01fe01e4043804b228609041488a6912b239746c685670ad208ac521873b0ebe0c3c8908e80829f09fc03c89270096050684a82dc817302e4092c0791f92409204ec09d00f209fc120804b006a04940a08917159e2b2c16e414180f229a431f8d590dc2425403c9106824b027403dc07900f5027604e800300c2012c01f8c992136335c0e080ab834a055a04eccd9013a337410e8cbd058a328c4fb851720b9027613f827b0156336c8638cd700e23dfc66583c5013a2e546518c9902230bb465e409d80a23dc404e40ab8222328c01f8cdb01d600b4562873d0e0e0c34665809b195e265404083c301563dc40cc8272822300fc66d8cdd19460b240758111078627441cb810f1995044666e821d19b2))) (q (q (ReplayFast.packedGroup 6 0x259441a8837121a24ec0c88966813b07d404180490262186430f803d015201842588607013a25e421684f8813b186430f803d00fe23ac258803d00c216c4326890101a607d4053408380c2186430f803d015201fc0b685b10962188401b864d010623540878925120e246c0fa80d1013a248c053c6d11b8a1b9c60280a1a0263cdc29b8824813b043c26c84cf11ee24840f38f391fe5020e01b815700c2188401b81450c32187c01e80a902da12c40248607025a07cc053809d0106046404bc6d11f61020e05584d9099e025c4db80a10105029e0f98049025a018430c861f007a01fc0b684b10c4202e426c84cf016603440728af315ca05fc053872503550396310861f0c3200f40b6807f09b2012409684cf016602a407280d1067e07cc35f8687096200dc30380f115d603d413d80f281eb05fc0f9812d0e1e1c2c3d787a90f1e1ef423d842b1802091c0a683f906d2113c57440f1843e079c385870d1e0a1c8c78b81ab048a05dc0be832b1591039657a8aef043e2c0205cc6190c3e00f405480b9021903560b488288173187c30c803d0c420124030807f096228840f9812d09f21b440e887d9039e05a40cf82af13f102ce54c8a95043e2a4a052c947011e23dc10f894c81430e9469f406188a235c401ec687007a1f7436b86b30c7a015c3108037028a1a1c3308049014201840ab40a185860b0469340618cc223b40968d48807b1a1c36b86b30c7a018430f818f0c42214430c811d0b1e38ec5ae804d007a19840248037157a10d448a8ad518e611648c540618c4200dc4a7404d8c42063201ec03707ce187c34386d70d66063c31e8851009218643108037129e0474122858f049e38ec0ab89ff131a03e401e8a27149a293c068815902fe11fc12d87bf0d3d012602486d7009a214407a862100c10136310861f0c3205b400e80490dae2ce407a86190c3e01fc054810d140a05b42d880370c9a039405c804d129629ec7e8821d09fa1a0c3738dc5126e2d147c28c010a6e15e47038fcf0b39013605c80e501ea186430f807f01520434502816d009a02cc5a281f501a202840798cbf0e1605f40bf878f16562d347c284cf1261028607a804d016602e4053820e809b03943108037009a05140d08d32809b02e407286190c3e02a408680f500fe281419c816d0b6203dc3038a711f221db47828f170432203c06881f70ee61c9c09487970e261dd4369914516923a7c7c28c01085215ec05280a106a603541d882650c6619c4145804d0be502e607280f50c32187c054810d02da00dc05c89bd13b6074c1008f870da60d2c5a48b6113d21dcc4e58797201e3e141e48a6481cb03dc07a803701ca0f9c4de40e58c32187c05480f706660392024c0f50c4200dc343867b0256269c0928ac715a20cbc0f78afb0092051448e810d1a661b4c0f487730e4e1c4c10b81a517422b8403280f0842f0cbc0be907d041f016c53241ef81ea18840958ad1006e269c33d8ac7065e19e457c8125096e3e1a095c12b0ec21db433d80f50c4200dc024803d041e04340f78f8e825704ac07ac28101e904ae33c867b0cde188401b8145041e07bc699812b05660c82107c145054904ae49e812b136907be1968333136907a64d382f9158d059629d816483cf07d417f41898b9a06220e4c0e717f901de03b89348293052400241af849a00120aac0130509052e3ee800481bb0374778411b8a1a0012073c307000903767d4800481b70e4c23240d5842e0d8a061c38d13cd0266136800480430cf411a400581ba072401080dd000a1ec4061402181ba008404c8005029e007406a80190b5a0e040a985c903ce09bc130409981ba00842d285ad003a03541c08edf0132006406d86190925036e06e8021003a16b406a838102a61b741eb869681ab0074002820e813300641e18005090a02640aa407584b2415a02cc24304f20f4a010c05901ba001403a848d00320084061c155057101d606e85ad0b4a046c06d4059800a03741eb85a50b5a007407380d502aa25642488e5b00e201d402c89d7029645a44f64059800a03741eb85a50b5a007407380d502aa25642488e5b00e201d434b86dd00b2055c0618e81096e0ac2073c62101b501d603a80dd057219e40e480051e760552072c0f5149501d626980dc803b03740f480e507ae16b45ee80e70cea054c33d801d00ea0aa2073c1e91cf600142c98f3b0d2e289436d86dd02aa039c6db8c1300e20fbc08689a513420bdc4d440e581ca0c12073c01908a200142c9810d02422b8c8728ade81cb06bc07280dd01ce44dc5db81e681cb06bc07280e783b6001434285430032089c34580e7047107a60e481db8a8600640028227157106be8ab801981aa006414e40d583de035414940758026006c11d8ac0803301d400c82a70a4614b429491bd03b632540d741db81ba01d400c91bd05460f5c43e892680ef0f5c43e401983b6006411b807504e209e403b852d0a4606bc493407783b6006411b80dd0b5a169476f401980ea076c06e8019000a053c11f8baf0a5201da0edc1e903b6090a0f4c0dd03d219a43428d7103cd07a615e80e5800a055203ac0dd00ea03942d685a51dbe08ec5a981d71e5d039603a80dd0a5217ec0f49019028a0aea03bc3d709da21f203ac2b901ba0b14002814f044a150c2fd824300fe01dc0728074858b) (ReplayFast.packedGroup 6 0x20aa013c027090e006c3ee882a804f006c7d481450db6142c04888f7099e00740138483007a0bbc103403d95ba0c245b4402783360bbc0b8895514ca02545b3907716c9007600e801b1f5205141ff809e803b006c7d488c3196a1434024803f010220aa00cc03d004e006c00c86db0296007412080611f864054755904b0cf2163c027403d8036076c0694027803e006c0a5806122f2090a00dc0d700b6009c05c803d0036003c7d484b10fba010c7b882910ec5010e007802f1c4e3a6400880430c4a18741318eab20a2094c0424043818a00fc0ab823d037a06fc04d80c901fa037c7e0812d1f663c6201ecfa900cd00be53288f702ae04b452389b30616023c0588b310085009e36d850b03ae350402d80b9004e1204713836105de3d245ed801306d9009e6a0803d091e1d3436d850b03b2009c01e805b1f5203140ea8d41017200bc7a48bdb00fe02a40e6803e80ff02a4180402f8c3a18945ae8e99073201840178011036601fc1de8084804f00f402d8fa9018a35043a680b9055a0d74070839f007e09fc01381bd073238b48b28f5c81c300f42478d408173035c144409f873e025c10d8669013e34940a38d94813f0e7c6c68097873e45a4165839f0309014605c815b012d009e7a68a46801743040708acb00a2216c00580270c9602dc1e883c3013e328c66582c10a7e15e481c409fa1820384565805100720dbc00580270c960f441e183d90052363c0728d88804f07146c9400b81c22b2c02883d107b24304078800b004e336c66b8c990222332a013c00b01e2038442d838d00720dbc565805107a20f0c86080271a9e39a47188e1702d60b341934027813e34cc87d8e08801703c40708d9100a23a841e88d890af200e41b78d831596328c1ec8d8f1a4a216c1c683c31af2069c0b582c312c6009c37b800b0212042c3bc83ad1ada28746c540f181c2216c1c6803906de2b2c02883d107860f6486080b7013e3a846c78d89194603966c88d83022603943f78eb281cf406412b40e59b1e1bac3bc9099085e065c6c5849721963594038815e813f027c0728e451cd2336c71881130a9a01141608bd10df208ac193865903f61cd439b86eb0dde439c2b683e507c63b82072c4050aea15e42bd8e431996373c0b287771b7103868338050804f009c099871717f5024626c809081bb09740304079804a18b200bc3cd0d1a006c06e80c50036003c03c868d01ba005c258860700d2055c891803f03da079413d827f022e04c43658fb0812b055c532813115b901e6346801b01ba0314007868d002e006c24e80dd1ee20ab4034815703ca00fc11e827f022e11a454082ef012a0a0c4248157007e08f4007827f08d201a436586910962181c1ff8fb104e6030c0d1812d1a5635e470a80791795025623486cb0d1a12c4303858b0c5219747d881a3025a0ffc6bc8e09064e32f200dc01700e2138200bc00f099e136400b901f077e00447d3401789b2133c343868d0c4a187400b82830a56048a00bc61d0fba136426786870d1a003c2c3858b012a0d74030801701c20eea00bc011002e006c4d58e9c81c33f0c1748762812b1f7426c84cf06ba003c7ac87630142018404a80e1077500be01782a081af00bc0a440d3805e06ba05cc02f041502ce01781fc815700bc08f40a9805e099a053c02f148902960178a1e814300bc112409d805e298a04bc02f0ed50256017818a811f00bc5c1408d842a153429b90350f02165439a4087805e04345358a01010e215400688f6810b054c2c88ede81070f640624081836e060a03ac2d31e9645ea031c6691f4e367202fc2990241010e36981ac801b16d4068833f040644b41438fe919c601d43e687d900be018c7828f17101e15ec040800d010a010c3a4400d899211ec78e800d0e8d010e0688082804b010c012408382fa05e41324025804a01ac3a286fa80c300bc0a74059803e2892026c1bd078600da024c00f0cd100f600783f4806f031401f401f801e1b5c0468bb701ce0b62007c061011e00dc5618059011e00dc56186d71fae003c00880131e4609e400f4037811e186430f865f01062d0c10287dd03b200dc87481b2806f013401e8037012e018402680490106197c01e81b10cc2025424289d70c9a0e6432586a1223e2cf420e8d4f1a4a34fc16090da812f3dfc0f140958106198433b808f007a197c0d882510c3e389c60483de811f00f40478d410c3e023c243809380b60d7a048c8dd02ad023e0028061007a187c36b8699012200f400286d70d3219dc33d861f042600dc18a80610c3209ac11d808f04d23f8c0088fd710ee04dc049409198f2090a047c20d0541018656580608107188401e861f0c3205b400e876e80c300f431080191ff637aa01ec03d0c4200dc0a28d33006e18848a9403d8c4200dc0a28083007a012409782c11a4900f604180610c32187c01e80a90962012431080370c0e02740d08091026a0ccc04787dd012a079404b409d8106186430f803d02da012404e84d9099e23dc050833302621f7405240a18c32187c03f816d0d7e12c4310803711a6237c4718791074a236409e80d7048a08b408e8f2703be0bd204ec0610c32187c01e80a900fe05b42d884b1006e193404e88e511ce234c46f82030da21b9c6028ce301a2028204ec08300c2186430f803d015201fc0b68331013a)) (q (ReplayFast.packedGroup 6 0xc47b88029808202d45f24009801600945e3802500162b6c33483a114c1001e00080330052008c156800304461cd439b87590dde01140188c31071a02dc6ff8e691cbe14ec0b986c70cb6144c18980070012010c01f40458052008c156802504461cf437e87350dd600cc01d8001042a1144034803118620dbc1c680151c623d746328e69008a2fec8739125213203bc07681c702d216cc0368aec80870cbc147404180a6058a018c003006100060008033004a090c01480230006012c1d0855d00623dc41e184050aea0a0a000c0010016009412180330052000c0188e151ee20f0c0718dfd1f8a10146eb857900aa390a01cc9b100310006019800300020f0c010cf710061000601a8025048600a401182ad0112002c11687390fe600cc02580e307323bd42cd84050ba2173c28a85190aee27dc0008021003208cc13c8c3e8043193c25440018e7a1c1c37e87350eb200a401182ad000600043ad806b01de03b46f6800700120104146828f015e01ec010403580660e3402540338006009a011c0bb0069000e00180230bf6003c7fe4023804604ec001c0330072000c0058025048600f4169866900bd000e00180e709c6082416e86af1f9a05d42fd81e11902185a01cc033018a00e405f804304f202cc0d4815103820094121823304ae0b7402c8547056e0caa021c033007202fc045808303820094030800301ce090c02c82dd052a0ba411d854704420d3409c403380ce03a401282430086019c1698033003201843ee804d00e6448c03e4073804a0064371840911ae01ca026c11b0fba0094169854704860ab417482e71586077489186dd00e6162c58b8be90de20edc41e8d428067019c019827900220134403403388a2009412182ad00ce0b4c64282230e761d7c39a86eb003201843ee8033003e01f2019c7dd000a151c16982ad05be0b9c0ee80770cee124c2468711073210bc7b486ad010e00cc1398aa12132092a048c27900bd019e0388066808708cc13c804280fb0094034829704ee267a03bc3490c9a0c3a039c069004a011e07e82771201009601280170582011a028c39f009100d615a8016804b00940b78034806720cc03b40258022024c1cf8241078600d401982ad004a09e407381f100a201cc774814300fa066401f4073803201740ad815512d6016a028c38d055a193404d8090804b0f0c156809300e600d40288199045204fc03e8025007f2b3401f405183e201741cf82410066012409b82f30286032c028815b02aa0604207896b050d024e0258035828200d404b8e9902820e6c1cf80990126143404a809b12d6021c01383d51b45026e3718408812b0504049827900360e7c120839b071a0ab404a83031c5636ec72e906320223d6a04acdbb1cba20bc6a440938282025c049800f0022448a049c1410736018412e8241073e38ac6dd8e5d1a92204429d90111891024672e855313ed02360fd808c807b00f416e408f80d202942728a7a80b70a5c4cf805b00d1023619f80d1036901fe13c801880f3018400dc011003203f4034890100360e3403c901920a901e62da901d180a03442da8f751b8a1b9c3e685371e0a01e478b4019803200445044019803e283400c806080df0c2400b401991d6006400b80d908ee4064366815700d201fc35489fd067605f4502806f0f9e1c8c260883903a203b406a40198032281203fc07f11d5021e2698844810b080c0ff80fc8103235c47a407f860627ea03ac0bb00ea019a03bc859010d016602c802280bf02843b1405b81a20a1a02ccb41004d013e2ed806e809b0e7c12180a10087007c3b1403d81d2009a01bc0d719b500c616b8d75002d00be1e181c3006d009e16a8ed3002d009605e80b51dc9008e5cb82dd002d000e00886dd0cf600143888695000603a48224003818a19ec03b81b9000609e479781d50b1a3c9c8ba8c3b020a090c29385bc803b1aa400b401b80e2013407e4019830e11a4366860b026207e42608fb0802f004450d818700b20064510846903f213041e1864d02f6211c4258101144201a478a87cd1e0a005c05589f900620e342b285b51e2e3fa4373880f001a009200cd177033228842608069020209ec13c8030802f01a450a85690155004e1cf82411549004602d801b0db63ea400c80110a1a06546a0859f096205140ea81d70026003c80f84330a8e0ee400b8627039617ec798802f16f23b4c22b803c8027004400d850d003a11c400e801100363ea40a2819500260f548b68145057d00760088048802703ec0a282311fbe351a008c01300363ea40a2801f004e0064005803f009e00441ea83b902e20afc240805e8023002c01f801b1f52051400e8c8505de004c0218027003200442a3913f01820bc4011807f130a326203fc351008a01fc81a808d0e6a0ff4051916e80470d4488f8e5719a63964304808c8023002c01f801b1f52051400e8c8505de004c021802700320d9c008913f01820bc4011815d06a2011403f83c9206a023439a873d0e6e45bc37586fd0dde028c1fe80da80ff353c73687f91cad00461b380110032007c027800b007e006c7d48145004e407c7fe83bf0bf63f6c0c9827c809f006c36d84cf04aa142c30a85470772075414f4013803a0e34049836105de148c00980c304ea104a021c2ab1f5200f611e803e804f007c00d80270422) (ReplayFast.packedGroup 5 0x44000807f000a03fc0348003003e03ac80c815703ca00e45dc8037018d00160008009000a01fc003801a80130124000800500fe006c034800308a20bec006803b1461001e891800100fe01a4001800d06122a3a001c0110002000c03f80090036002c07f801f01d611dc003400b803e448c0008069001601fc006c0d1050e017413b400b803e448c000801f00fe002400d800300022a3c03f910d203200044cf801d147e055c0058a7b025a00b45f280150062009418b80228013000403f80690b6a001407f80c7003e03ac0428472800b000403f801f00d2119c0048ce3000a029c47a4005800201a40278219000a214c0069019005d00260348a5d120211bc547400583f6019403485b5000a03fc23980ea800b01a42da80d1050e15cc54740038002007c03f800500e2003c0048243045a0004228800302d2004c14b8f2f03ae01d2009c001000607ac0ab80690b6a09dc068880f133e1d5400e807b147d003e2288003001e05ac014400f80021144001802700b6007400b816700d2055c096800f04ee041a007c0ff1fc20232002c45100ba004c02d4003808e01a2000c0010066003c73d80018006017c0008242800700d4008801f01ba1d8c00c849110de001a000c01100061d8c000800301ba00641cf896b000d000e02880018002007c49c40018006090400f801100d215a407580a7031221b42b1805d01ba001404e886f0ec60a1c08a8f5500260334067802b0042000411781610b9e049c047403b801e040a01cc2ad00dd005e01e80168037097400d403784ba01e201ac1c9002d0066581801880670ab4752403184ba094a000c0011ac500b60008d268053000469240278002324a012c0011add008e0008d66804300046cc401585a6005a005c0011af500260008ca2800f00046c640039b22000600380010046000c0048029004d00260128001001602b401a80308003035c0018033004200cc01d8015005a0094121855d00460004286806104d2017c334819d00c6204a000c0250486000413c82690011000601c8357006600ec00a802d004a090c0008003093643841888057006e0cd201cc0330076005401680250486008c001883f159e024201bc1bb076a097a004c0250002008c1568008805b008c0018399053500560168015004a00d61d0804a805b009400a802d00630e84040402d804a02b400ac031002a3dc40194015878600c40128001006630c465e838d004a000401b801512e632bc01c8025048608b40008023055a00dc66c80151db23e642e8802d0aee071c254400984920182000c0d700020f0c003c0331ee200c2000c0070066000401180350012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25994 : (runProg 6 (evenMask 217) (s25994,get4 s25994 0) p25994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h82 h84 h86 h88 h92 h94 h98 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z5318 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2105,(R (R Z6268 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5404 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2273,Z6712,Z2273,Z2273⟩,(R u127 Z3165 127)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u28 Z1401 28),Z5578,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2492,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2492,Z2492⟩,Z3372⟩,⟨⟨(R u15 Z630 15),(R (R Z5074 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,Z5807,Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3880,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5336 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2148,Z6426,Z2148,Z2148⟩,⟨(R u126 Z3004 126),(R (R Z7730 u94 94) u116 116),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z249,(R (R Z4788 u22 22) u86 86),Z249,Z249⟩,⟨Z1280,(R Z5436 u106 106),Z1280,Z1280⟩,⟨Z2329,(R Z6755 u82 82),Z2329,Z2329⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z452 65),(R Z4974 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5632 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z7044 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3451⟩,⟨⟨Z683,Z5104,Z683,Z683⟩,⟨(R (R Z1869 u104 104) u116 116),Z5869,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z2781 126),(R (R Z7300 u40 40) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5360 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2224,Z6600,Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z295,Z4823,Z295,Z295⟩,⟨(R u28 Z1299 28),Z5517,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2361,Z6848,Z2361,Z2361⟩,(R u127 Z3258 127)⟩,⟨⟨Z502,(R Z4998 u76 76),Z502,Z502⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5722,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z7146,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩,⟨⟨Z719,Z5143,Z719,Z719⟩,⟨(R Z1923 u97 97),Z6026,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2846 127),(R Z7389 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩,⟨⟨⟨Z148,(R (R (R Z4287 u22 22) u86 86) u106 106),Z148,Z148⟩,⟨Z1142,(R (R Z5380 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2250,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2250,Z2250⟩,⟨Z3109,(R (R Z7826 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4914 u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1343 28),(R Z5544 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2396 u106 106),(R Z6881 u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z556 79),(R Z5025 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5750,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨Z2652,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u79 Z748 79),Z5168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z6128 u94 94),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7581 u40 40) u94 94) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R (R Z5323 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2122,Z6288,Z2122,Z2122⟩,⟨Z2968,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4744 u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5409 u22 22) u86 86),Z1236,Z1236⟩,⟨(R Z2289 u106 106),Z6723,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u126 Z3211 126)⟩,⟨⟨(R u1 Z414 1),(R Z4953 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1410 28),Z5598,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2503,Z7004,Z2503,Z2503⟩,Z3380⟩,⟨⟨(R u79 Z646 79),(R (R Z5078 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u97 97),(R Z5821 u106 106),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2739 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R (R Z5342 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2157 u34 34),Z6446,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3018,(R (R Z7776 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z265,(R (R (R Z4792 u22 22) u86 86) u106 106),Z265,Z265⟩,⟨Z1286,(R Z5457 u106 106),Z1286,Z1286⟩,⟨Z2343,(R Z6762 u82 82),Z2343,Z2343⟩,(R u63 Z3241 63)⟩,⟨⟨Z465,(R Z4980 u76 76),Z465,Z465⟩,⟨(R Z1496 u94 94),Z5650,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨Z691,Z5111,Z691,Z691⟩,⟨Z1893,(R Z5962 u82 82),Z1893,Z1893⟩,⟨Z2791,(R Z7344 u94 94),Z2791,Z2791⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4258 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),(R (R Z5365 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2237,Z6612,Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R Z7805 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4855,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u28 Z1303 28),Z5527,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2370,Z6854,Z2370,Z2370⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5005 u76 76) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1606,Z5729,Z1606,Z1606⟩,⟨Z2594,(R (R Z7153 u40 40) u104 104),Z2594,Z2594⟩,Z3517⟩,⟨⟨(R Z723 u94 94),Z5149,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1934,Z6042,Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3749⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4302 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1156 88),(R (R Z5385 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2254,(R (R Z6647 u40 40) u104 104),Z2254,Z2254⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R (R Z7830 u40 40) u104 104) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4919 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z5553,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6896,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R u28 Z573 28),(R Z5034 u76 76),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1765,Z5759,Z1765,Z1765⟩,⟨Z2664,(R (R Z7216 u82 82) u94 94),Z2664,Z2664⟩,Z3604⟩,⟨⟨(R u79 Z752 79),(R Z5174 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2002 u40 40),(R (R Z6144 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),(R Z7587 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z794 79),(R (R Z5328 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z6322 u40 40) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z2988 u62 62),(R (R (R Z7713 u40 40) u94 94) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4752 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R (R Z5415 u22 22) u86 86),Z1262,Z1262⟩,⟨(R Z2293 u76 76),Z6729,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u126 Z3220 126)⟩,⟨⟨(R u65 Z434 65),(R Z4964 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5602,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u49 Z2510 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3395⟩,⟨⟨(R u79 Z657 79),(R (R Z5082 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1827,(R Z5841 u106 106),Z1827,Z1827⟩,⟨Z2750,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2750,Z2750⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4070 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z5348 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2191,(R (R Z6574 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R (R Z7780 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z275,(R (R Z4797 u22 22) u86 86),Z275,Z275⟩,⟨(R u28 Z1290 28),Z5483,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2348,Z6788,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨Z478,(R (R Z4984 u76 76) u106 106),Z478,Z478⟩,⟨Z1506,Z5700,Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z7102,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨Z702,Z5125,Z702,Z702⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨Z2806,(R Z7351 u94 94),Z2806,Z2806⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4270 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R (R Z5369 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2242,(R (R Z6632 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3082,(R (R Z7818 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R Z5535 u106 106),Z1308,Z1308⟩,⟨Z2378,Z6861,Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z517 15),(R Z5009 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3536⟩,⟨⟨(R u15 Z735 15),(R Z5158 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u98 Z1957 98),Z6070,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2870,Z7463,Z2870,Z2870⟩,Z3760⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4462,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 Z1162 88),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2258,Z6656,Z2258,Z2258⟩,⟨(R u63 Z3137 63),Z7836,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),(R Z5559 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨(R u28 Z582 28),(R (R Z5040 u76 76) u106 106),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1788,Z5775,Z1788,Z1788⟩,⟨(R Z2672 u20 20),(R Z7223 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3617⟩,⟨⟨Z758,Z5179,Z758,Z758⟩,⟨(R Z2025 u104 104),(R Z6202 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5332 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2140,(R Z6408 u94 94),Z2140,Z2140⟩,⟨(R u126 Z2992 126),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4784 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1268,Z5426,Z1268,Z1268⟩,⟨Z2318,(R (R Z6741 u40 40) u104 104),Z2318,Z2318⟩,(R u126 (R Z3227 u94 94) 126)⟩,⟨⟨(R u65 Z446 65),(R Z4970 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1453,Z5606,Z1453,Z1453⟩,⟨(R u49 Z2518 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩,⟨⟨Z671,(R (R Z5086 u22 22) u86 86),Z671,Z671⟩,⟨(R u98 Z1846 98),Z5853,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2776 u22 22),(R Z7285 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3688⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4114 u76 76),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z951 84),(R (R Z5354 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2217,Z6584,Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R Z7794 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z286,Z4818,Z286,Z286⟩,⟨Z1294,Z5512,Z1294,Z1294⟩,⟨Z2353,(R Z6815 u116 116),Z2353,Z2353⟩,(R u127 Z3254 127)⟩,⟨⟨Z483,(R Z4991 u76 76),Z483,Z483⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5715,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z7139,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3491⟩,⟨⟨Z710,Z5139,Z710,Z710⟩,⟨(R Z1918 u97 97),(R Z6018 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z2834 127),(R (R Z7370 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4279 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5375 u22 22) u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2246,(R (R Z6638 u40 40) u104 104),Z2246,Z2246⟩,⟨(R u28 Z3089 28),(R (R Z7822 u40 40) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4909 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5539,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2388 126),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u15 Z531 15),(R Z5017 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u98 Z1751 98),Z5743,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2634 113),Z7165,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨(R u79 Z744 79),Z5163,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u98 Z1968 98),(R (R Z6076 u40 40) u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7472 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3764⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4554,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2262,Z6684,Z2262,Z2262⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7846 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u28 Z1395 28),(R Z5567 u106 106),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2476 u40 40),(R (R Z6925 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3352⟩,⟨⟨(R u15 Z619 15),(R Z5051 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1797,(R Z5796 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R u15 Z762 15),(R (R Z5313 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R Z6228 u82 82),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z7613 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z5319 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,Z6272,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z7623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4737 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5405 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2274,Z6713,Z2274,Z2274⟩,(R u127 Z3166 127)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u28 Z1404 28),Z5581,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2493,(R Z6987 u94 94),Z2493,Z2493⟩,Z3373⟩,⟨⟨(R u15 Z632 15),(R (R Z5075 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1812 u97 97),Z5814,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2732 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5337 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2149,(R Z6438 u116 116),Z2149,Z2149⟩,⟨Z3006,(R (R Z7731 u94 94) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z251,(R (R Z4789 u22 22) u86 86),Z251,Z251⟩,⟨Z1282,Z5439,Z1282,Z1282⟩,⟨Z2330,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2330,Z2330⟩,(R u63 Z3234 63)⟩,⟨⟨Z455,(R Z4975 u76 76),Z455,Z455⟩,⟨Z1490,(R Z5634 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z7045 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨Z688,Z5105,Z688,Z688⟩,⟨Z1871,(R (R Z5926 u40 40) u104 104),Z1871,Z1871⟩,⟨Z2782,Z7302,Z2782,Z2782⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4174,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R Z5361 u22 22) u86 86),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z2230,(R (R Z6602 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4827,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 Z1300 28),Z5518,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2363,(R (R Z6849 u40 40) u104 104),Z2363,Z2363⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5002 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5723,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z7147,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3500⟩,⟨⟨(R Z720 u94 94),Z5144,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u127 Z2847 127),Z7390,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3742⟩⟩,⟨⟨⟨Z152,(R (R Z4290 u22 22) u86 86),Z152,Z152⟩,⟨(R Z1151 u24 24),(R (R Z5382 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2251,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2251,Z2251⟩,⟨(R Z3118 u116 116),(R (R (R Z7827 u40 40) u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4916 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,Z5547,Z1355,Z1355⟩,⟨Z2401,(R Z6882 u116 116),Z2401,Z2401⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z557 79),(R Z5027 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5754 u106 106),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2653,(R Z7183 u82 82),Z2653,Z2653⟩,Z3591⟩,⟨⟨(R u79 Z749 79),Z5170,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,Z6138,Z1989,Z1989⟩,⟨Z2912,(R Z7583 u94 94),Z2912,Z2912⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R (R Z5324 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2125,Z6292,Z2125,Z2125⟩,⟨Z2981,(R (R Z7702 u94 94) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z221 65),(R Z4747 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R (R Z5410 u22 22) u86 86),Z1242,Z1242⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6724 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u126 Z3214 126)⟩,⟨⟨(R u1 Z415 1),(R Z4955 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1413 28),Z5599,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2504 u104 104),Z7007,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3392⟩,⟨⟨(R u79 Z647 79),(R (R Z5079 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1817 u97 97),Z5828,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2743 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3911 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z889 u22 22),(R (R Z5343 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2159,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2159,Z2159⟩,⟨(R u63 Z3019 63),(R (R Z7777 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4794 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1287,Z5461,Z1287,Z1287⟩,⟨Z2344,(R Z6776 u116 116),Z2344,Z2344⟩,(R u63 Z3247 63)⟩,⟨⟨Z471,(R Z4981 u76 76),Z471,Z471⟩,⟨(R Z1497 u94 94),(R Z5656 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),(R Z7051 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨Z693,Z5112,Z693,Z693⟩,⟨Z1894,Z5970,Z1894,Z1894⟩,⟨(R u126 Z2793 126),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4259 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2238,Z6622,Z2238,Z2238⟩,⟨Z3068,Z7811,Z3068,Z3068⟩⟩,⟨⟨Z300,Z4857,Z300,Z300⟩,⟨(R u28 Z1304 28),Z5532,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R Z2372 u62 62),(R (R Z6856 u40 40) u104 104),(R Z2372 u62 62),(R Z2372 u62 62)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5006 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1630 u24 24),Z5730,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3519⟩,⟨⟨(R u15 Z727 15),(R Z5150 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1944,Z6050,Z1944,Z1944⟩,⟨Z2855,(R (R Z7454 u40 40) u104 104),Z2855,Z2855⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4306 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),(R (R Z5386 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2255,(R (R Z6648 u40 40) u104 104),Z2255,Z2255⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R (R Z7831 u40 40) u104 104) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z353,(R (R (R Z4937 u22 22) u76 76) u86 86),Z353,Z353⟩,⟨Z1383,Z5554,Z1383,Z1383⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6898 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u28 Z579 28),(R (R Z5036 u76 76) u106 106),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1770,(R Z5768 u106 106),Z1770,Z1770⟩,⟨(R Z2669 u20 20),(R Z7219 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3613⟩,⟨⟨(R u79 Z753 79),(R Z5175 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R Z6182 u82 82),Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z7597,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R (R Z5329 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z6324 u40 40) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2989,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1264,Z5422,Z1264,Z1264⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6731 u82 82),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u126 Z3224 126)⟩,⟨⟨(R u65 Z437 65),(R Z4966 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5603,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u49 Z2511 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3397⟩,⟨⟨(R u79 Z658 79),(R (R Z5083 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,(R Z5843 u106 106),Z1828,Z1828⟩,⟨Z2753,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2753,Z2753⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4078 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R Z5349 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2204,(R (R Z6575 u40 40) u104 104),Z2204,Z2204⟩,⟨(R u63 Z3030 63),(R (R Z7781 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z277,Z4815,Z277,Z277⟩,⟨(R u28 Z1291 28),(R Z5492 u106 106),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2349,(R Z6790 u116 116),Z2349,Z2349⟩,(R u127 Z3251 127)⟩,⟨⟨Z480,(R Z4987 u76 76),Z480,Z480⟩,⟨Z1512,Z5705,Z1512,Z1512⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3467⟩,⟨⟨Z704,Z5127,Z704,Z704⟩,⟨Z1900,(R (R Z6002 u40 40) u104 104),Z1900,Z1900⟩,⟨(R u63 Z2814 63),(R (R Z7363 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4275 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R (R Z5370 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2243,(R (R Z6634 u40 40) u104 104),Z2243,Z2243⟩,⟨Z3085,(R (R Z7819 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z309 15),(R Z4906 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,Z5536,Z1324,Z1324⟩,⟨(R u126 Z2382 126),(R (R Z6863 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z518 15),(R Z5010 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z7158,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3540⟩,⟨⟨(R u15 Z741 15),Z5159,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1958,(R (R Z6073 u40 40) u104 104),Z1958,Z1958⟩,⟨(R Z2880 u40 40),(R (R Z7469 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3761⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4470,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1167,(R (R Z5394 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2259,Z6668,Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R Z7837 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),Z5561,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6912 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u28 Z585 28),(R Z5043 u76 76),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1789,Z5777,Z1789,Z1789⟩,⟨(R Z2673 u20 20),(R (R Z7224 u82 82) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3618⟩,⟨⟨(R u15 Z759 15),Z5183,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2027 u104 104),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2935,Z7607,Z2935,Z2935⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2142,Z6414,Z2142,Z2142⟩,⟨Z2995,(R Z7718 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4785 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,Z5427,Z1273,Z1273⟩,⟨Z2319,(R Z6745 u116 116),Z2319,Z2319⟩,(R u126 (R Z3228 u94 94) 126)⟩,⟨⟨(R u65 Z447 65),(R Z4971 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1454,Z5621,Z1454,Z1454⟩,⟨(R u49 Z2522 49),(R Z7024 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3418⟩,⟨⟨Z676,Z5088,Z676,Z676⟩,⟨(R u98 Z1848 98),Z5855,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2777 u22 22) u62 62),(R Z7286 u82 82),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,Z3697⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4125 u22 22) u86 86),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z952 84),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2218,Z6588,Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R Z7795 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z288,(R Z4819 u106 106),Z288,Z288⟩,⟨Z1296,(R Z5514 u106 106),Z1296,Z1296⟩,⟨Z2355,Z6816,Z2355,Z2355⟩,(R u127 Z3255 127)⟩,⟨⟨Z484,(R Z4994 u76 76),Z484,Z484⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5718 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z7142 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨Z712,Z5140,Z712,Z712⟩,⟨(R Z1919 u97 97),(R Z6019 u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z2837 127),(R (R Z7378 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3730⟩⟩,⟨⟨⟨Z139,(R (R Z4282 u22 22) u86 86),Z139,Z139⟩,⟨Z1075,(R (R Z5376 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2247,(R (R Z6639 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u28 Z3091 28),(R (R Z7823 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4910 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5540,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2389,(R (R Z6867 u40 40) u104 104),Z2389,Z2389⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z550 79),(R Z5019 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u98 Z1754 98),Z5744,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2635 113),(R Z7167 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩,⟨⟨(R u79 Z745 79),(R Z5165 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 Z1969 98),Z6084,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7481,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3765⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4561 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2263,Z6688,Z2263,Z2263⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7848,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u28 Z1397 28),(R Z5568 u106 106),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2477,Z6927,Z2477,Z2477⟩,Z3353⟩,⟨⟨(R u15 Z620 15),(R Z5052 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1798,(R Z5798 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R (R Z7243 u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R u15 Z763 15),(R (R Z5314 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2084,(R Z6230 u82 82),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R (R Z7614 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2108,Z6276,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z7630 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4738 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5406 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2276,(R Z6714 u82 82),Z2276,Z2276⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u28 Z1406 28),Z5587,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2501 u104 104),(R (R Z7002 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3375⟩,⟨⟨(R u15 Z634 15),(R (R Z5076 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u97 97),(R Z5817 u106 106),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2733 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5338 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2152,Z6442,Z2152,Z2152⟩,⟨(R u126 Z3009 126),(R (R Z7769 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z258,(R (R Z4790 u22 22) u86 86),Z258,Z258⟩,⟨Z1283,Z5441,Z1283,Z1283⟩,⟨Z2339,(R Z6759 u82 82),Z2339,Z2339⟩,(R u63 Z3237 63)⟩,⟨⟨Z459,(R Z4976 u76 76),Z459,Z459⟩,⟨(R Z1494 u94 94),Z5643,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3455⟩,⟨⟨Z689,Z5107,Z689,Z689⟩,⟨Z1873,(R (R Z5927 u40 40) u104 104),Z1873,Z1873⟩,⟨(R u126 Z2787 126),(R Z7321 u94 94),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4254 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R (R Z5363 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2231,(R (R Z6603 u40 40) u104 104),Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4836,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u28 Z1301 28),Z5519,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2366,Z6852,Z2366,Z2366⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5003 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7149 u116 116),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3501⟩,⟨⟨(R Z721 u94 94),Z5145,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1932,(R Z6034 u82 82),Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R Z7396 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨Z159,(R (R Z4294 u22 22) u86 86),Z159,Z159⟩,⟨(R Z1153 u24 24),(R (R (R Z5383 u22 22) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,(R (R Z6645 u40 40) u104 104),Z2252,Z2252⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7828 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4917 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,Z5551,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z562 u76 76),(R Z5032 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5755,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2658,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2658,Z2658⟩,Z3595⟩,⟨⟨(R u79 Z750 79),(R Z5172 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,(R (R Z6142 u40 40) u104 104),Z1990,Z1990⟩,⟨(R u49 Z2920 49),(R (R Z7585 u94 94) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R (R Z5325 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6298,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R Z2986 u62 62),(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4748 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1259,(R (R Z5412 u22 22) u86 86),Z1259,Z1259⟩,⟨(R (R Z2291 u76 76) u106 106),Z6726,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u126 Z3215 126)⟩,⟨⟨(R u1 Z424 1),(R Z4958 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5600,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2505 u104 104),(R (R Z7009 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3393⟩,⟨⟨(R u79 Z648 79),(R (R Z5080 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R Z5838 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3986 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5344 u22 22) u86 86),Z917,Z917⟩,⟨(R Z2162 u34 34),(R Z6532 u94 94),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u63 Z3023 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4795 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1288,Z5462,Z1288,Z1288⟩,⟨Z2345,Z6777,Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨Z472,(R Z4982 u76 76),Z472,Z472⟩,⟨Z1501,Z5659,Z1501,Z1501⟩,⟨(R u113 Z2534 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨Z694,Z5116,Z694,Z694⟩,⟨Z1896,Z5978,Z1896,Z1896⟩,⟨(R u126 Z2796 126),(R Z7348 u94 94),(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4262 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R Z5367 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2240,Z6624,Z2240,Z2240⟩,⟨Z3071,(R Z7815 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z302 15),Z4874,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1305,Z5533,Z1305,Z1305⟩,⟨Z2376,Z6858,Z2376,Z2376⟩,(R u63 Z3270 63)⟩,⟨⟨Z512,(R Z5007 u76 76),Z512,Z512⟩,⟨(R u88 Z1652 88),(R Z5733 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2597 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩,⟨⟨(R u15 Z728 15),Z5152,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u98 Z1955 98),Z6066,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2859,Z7459,Z2859,Z2859⟩,Z3758⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4307 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5387 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2256,(R (R Z6651 u40 40) u104 104),Z2256,Z2256⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7832 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z354,(R (R (R Z4938 u22 22) u76 76) u86 86),Z354,Z354⟩,⟨Z1387,Z5555,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6899,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3319⟩,⟨⟨Z580,(R (R Z5037 u76 76) u106 106),Z580,Z580⟩,⟨Z1786,(R Z5770 u106 106),Z1786,Z1786⟩,⟨(R Z2670 u20 20),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3614⟩,⟨⟨(R u79 Z754 79),(R Z5176 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,(R Z6184 u82 82),Z2016,Z2016⟩,⟨(R u49 Z2929 49),(R (R Z7598 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5330 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2137,Z6342,Z2137,Z2137⟩,⟨(R Z2990 u62 62),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4761 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,Z5423,Z1265,Z1265⟩,⟨Z2295,(R Z6737 u94 94),Z2295,Z2295⟩,(R u126 (R Z3225 u94 94) 126)⟩,⟨⟨(R u65 Z440 65),(R Z4968 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z5604,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3399⟩,⟨⟨(R u79 Z659 79),(R (R Z5084 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1838,(R Z5845 u106 106),Z1838,Z1838⟩,⟨Z2756,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2756,Z2756⟩,Z3684⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4089 u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z949 84),(R (R Z5350 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2212,(R (R Z6576 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z7786,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z282,Z4816,Z282,Z282⟩,⟨(R u28 Z1292 28),Z5510,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2350,Z6791,Z2350,Z2350⟩,(R u127 Z3252 127)⟩,⟨⟨Z481,(R Z4988 u76 76),Z481,Z481⟩,⟨(R (R Z1525 u22 22) u62 62),Z5713,(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨Z2541,(R Z7123 u94 94),Z2541,Z2541⟩,Z3488⟩,⟨⟨Z706,(R Z5131 u106 106),Z706,Z706⟩,⟨Z1901,(R (R Z6003 u40 40) u104 104),Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z7365,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4277 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R (R Z5371 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2244,(R (R Z6635 u40 40) u104 104),Z2244,Z2244⟩,⟨(R u28 Z3086 28),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4907 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z5537,(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2383,(R (R Z6864 u40 40) u104 104),Z2383,Z2383⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z5014 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5739,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z7159,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨(R u79 Z742 79),Z5160,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1959,(R (R Z6074 u40 40) u104 104),Z1959,Z1959⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7470 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4494,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1168,(R (R Z5395 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2260,Z6670,Z2260,Z2260⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7839,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4942 u22 22) u76 76) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1392 u92 92),Z5563,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,(R Z6916 u82 82),Z2454,Z2454⟩,Z3325⟩,⟨⟨Z587,(R Z5045 u76 76),Z587,Z587⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨Z2700,(R Z7226 u82 82),Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u15 Z760 15),Z5185,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2028 u104 104),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7609 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5334 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2143,Z6418,Z2143,Z2143⟩,⟨(R u126 Z2998 126),(R (R Z7724 u94 94) u116 116),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z244,(R (R Z4786 u22 22) u86 86),Z244,Z244⟩,⟨Z1274,Z5432,Z1274,Z1274⟩,⟨Z2326,Z6746,Z2326,Z2326⟩,(R u126 (R Z3229 u94 94) 126)⟩,⟨⟨(R u65 Z449 65),(R (R Z4972 u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z5628,Z1465,Z1465⟩,⟨(R u49 Z2524 49),Z7029,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3420⟩,⟨⟨Z677,Z5091,Z677,Z677⟩,⟨Z1853,Z5858,Z1853,Z1853⟩,⟨(R (R Z2778 u22 22) u62 62),(R (R Z7290 u82 82) u116 116),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,Z3699⟩⟩,⟨⟨⟨Z88,(R (R Z4126 u22 22) u86 86),Z88,Z88⟩,⟨(R u84 Z953 84),(R (R Z5358 u22 22) u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2219,Z6596,Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z291,Z4821,Z291,Z291⟩,⟨Z1297,Z5515,Z1297,Z1297⟩,⟨Z2357,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2357,Z2357⟩,(R u127 Z3256 127)⟩,⟨⟨Z485,(R (R Z4995 u76 76) u106 106),Z485,Z485⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5720,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z7143,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨Z715,(R Z5141 u106 106),Z715,Z715⟩,⟨(R Z1920 u97 97),Z6022,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z2840 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R (R Z4285 u22 22) u86 86) u106 106),Z141,Z141⟩,⟨Z1129,(R (R Z5378 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2248,(R (R Z6640 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3092,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z334 79),(R Z4912 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5542,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u126 Z2390 126),(R (R Z6868 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5022 u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u98 Z1757 98),Z5747,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2636 113),(R Z7170 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3582⟩,⟨⟨(R u79 Z746 79),Z5166,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1970,(R Z6090 u116 116),Z1970,Z1970⟩,⟨(R u88 Z2889 88),(R Z7486 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3769⟩⟩,⟨⟨⟨Z194,Z4674,Z194,Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2264,(R Z6706 u116 116),Z2264,Z2264⟩,⟨(R u127 Z3162 127),(R Z7850 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z390,(R (R (R Z4946 u22 22) u76 76) u86 86),Z390,Z390⟩,⟨(R u28 Z1398 28),(R Z5569 u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2478 u40 40),(R Z6960 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3357⟩,⟨⟨(R u15 Z621 15),(R Z5054 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,(R Z5800 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩,⟨⟨(R u15 Z764 15),(R (R Z5315 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2099,(R Z6232 u82 82),Z2099,Z2099⟩,⟨(R u113 Z2952 113),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z5322 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2109,Z6280,Z2109,Z2109⟩,⟨Z2965,(R Z7631 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z212 1),(R Z4740 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1235,(R (R Z5408 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2285,Z6722,Z2285,Z2285⟩,(R u126 Z3209 126)⟩,⟨⟨Z406,(R Z4952 u76 76),Z406,Z406⟩,⟨(R u28 Z1407 28),Z5594,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2502 u104 104),Z7003,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3378⟩,⟨⟨(R u79 Z645 79),(R (R Z5077 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u97 97),(R Z5819 u106 106),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2738 113),(R Z7263 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5341 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2155,Z6444,Z2155,Z2155⟩,⟨(R Z3015 u106 106),Z7774,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z262,(R (R Z4791 u22 22) u86 86),Z262,Z262⟩,⟨Z1285,Z5446,Z1285,Z1285⟩,⟨Z2342,(R (R Z6761 u82 82) u116 116),Z2342,Z2342⟩,(R u63 Z3238 63)⟩,⟨⟨Z463,(R Z4977 u76 76),Z463,Z463⟩,⟨(R Z1495 u94 94),Z5648,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),(R Z7048 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨Z690,(R Z5108 u106 106),Z690,Z690⟩,⟨Z1892,Z5954,Z1892,Z1892⟩,⟨(R u126 Z2790 126),(R (R Z7325 u40 40) u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4257 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R (R Z5364 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2236,(R (R Z6604 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4852 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u28 Z1302 28),(R Z5525 u106 106),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2369 u62 62),(R Z6853 u116 116),(R Z2369 u62 62),(R Z2369 u62 62)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5004 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5728,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z7152 u40 40) u104 104),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3505⟩,⟨⟨(R Z722 u94 94),Z5146,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1933,Z6040,Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R (R Z7416 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4298 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),(R (R Z5384 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2253,(R (R Z6646 u40 40) u104 104),Z2253,Z2253⟩,⟨(R Z3120 u92 92),(R (R Z7829 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4918 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5552 u106 106),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6894 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u28 Z568 28),(R Z5033 u76 76),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5756,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2659,(R Z7197 u82 82),Z2659,Z2659⟩,Z3602⟩,⟨⟨(R u79 Z751 79),(R Z5173 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2001 u40 40),(R (R Z6143 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7586 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R (R Z5327 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6318,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R Z2987 u62 62),(R (R (R Z7712 u40 40) u94 94) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4749 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,(R (R Z5413 u22 22) u86 86),Z1260,Z1260⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6728 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u126 Z3217 126)⟩,⟨⟨(R u1 Z426 1),(R (R Z4959 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5601 u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u49 Z2509 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3394⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1826,(R Z5839 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z5347 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4796 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u28 Z1289 28),Z5482,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2347,(R (R Z6786 u40 40) u104 104),Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨Z475,(R Z4983 u76 76),Z475,Z475⟩,⟨Z1503,(R Z5689 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨Z695,(R Z5120 u106 106),Z695,Z695⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨(R Z2802 u86 86),(R (R Z7350 u94 94) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4266 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R (R Z5368 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2241,(R (R Z6631 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u28 Z3080 28),(R Z7816 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4885 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1306,Z5534,Z1306,Z1306⟩,⟨(R u126 Z2377 126),(R Z6860 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z513 15),(R Z5008 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5734 u106 106),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2598 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),Z5153,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u98 Z1956 98),Z6068,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2860,(R (R Z7461 u40 40) u104 104),Z2860,Z2860⟩,Z3759⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4426,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5388 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2257,(R (R Z6652 u40 40) u104 104),Z2257,Z2257⟩,⟨Z3124,Z7833,Z3124,Z3124⟩⟩,⟨⟨Z364,(R (R (R Z4939 u22 22) u76 76) u86 86),Z364,Z364⟩,⟨(R Z1388 u92 92),Z5556,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6904 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u28 Z581 28),(R (R Z5038 u76 76) u106 106),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1787,(R Z5772 u106 106),Z1787,Z1787⟩,⟨(R Z2671 u20 20),(R Z7222 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),Z5178,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2024 u104 104),(R (R Z6192 u82 82) u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),Z7601,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5331 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2139,Z6346,Z2139,Z2139⟩,⟨(R Z2991 u62 62),(R (R (R Z7716 u40 40) u94 94) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z237 65),Z4764,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1267,(R Z5424 u106 106),Z1267,Z1267⟩,⟨Z2300,Z6739,Z2300,Z2300⟩,(R u126 (R Z3226 u94 94) 126)⟩,⟨⟨(R u65 Z441 65),(R Z4969 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z5605,Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3413⟩,⟨⟨(R u79 Z660 79),(R (R Z5085 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1843 u40 40),(R Z5848 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2775 u22 22) u62 62),(R (R Z7284 u82 82) u116 116),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4091 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R (R Z5352 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2214,Z6580,Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R Z7788 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,Z4817,Z284,Z284⟩,⟨Z1293,Z5511,Z1293,Z1293⟩,⟨Z2352,(R (R Z6811 u40 40) u104 104),Z2352,Z2352⟩,(R u127 Z3253 127)⟩,⟨⟨Z482,(R Z4989 u76 76),Z482,Z482⟩,⟨Z1553,Z5714,Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3489⟩,⟨⟨Z708,Z5136,Z708,Z708⟩,⟨Z1906,(R (R Z6004 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z7368,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4278 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R (R Z5373 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2245,(R (R Z6636 u40 40) u104 104),Z2245,Z2245⟩,⟨(R u28 Z3087 28),(R (R Z7821 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4908 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5538,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u126 Z2384 126),(R (R Z6865 u40 40) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u15 Z524 15),(R Z5015 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u98 Z1750 98),Z5740,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2633 113),Z7163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3543⟩,⟨⟨(R u79 Z743 79),Z5161,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 Z1967 98),(R (R Z6075 u40 40) u104 104),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7471 u40 40) u104 104) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4546,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1181,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1181,Z1181⟩,⟨Z2261,Z6672,Z2261,Z2261⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7845,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4943 u22 22) u76 76) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R Z5566 u106 106),Z1393,Z1393⟩,⟨(R Z2475 u40 40),(R Z6921 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3351⟩,⟨⟨Z618,(R Z5047 u76 76),Z618,Z618⟩,⟨Z1796,Z5792,Z1796,Z1796⟩,⟨(R u49 Z2705 49),(R (R Z7239 u82 82) u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3620⟩,⟨⟨(R u15 Z761 15),Z5187,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R Z7612 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5335 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2146,(R (R Z6422 u40 40) u104 104),Z2146,Z2146⟩,⟨(R u126 Z3002 126),(R Z7726 u94 94),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z247,(R (R Z4787 u22 22) u86 86),Z247,Z247⟩,⟨Z1277,Z5435,Z1277,Z1277⟩,⟨Z2328,Z6747,Z2328,Z2328⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z450 65),(R Z4973 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,Z5630,Z1466,Z1466⟩,⟨(R u113 Z2525 113),(R Z7035 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨Z679,Z5102,Z679,Z679⟩,⟨(R u98 Z1859 98),Z5866,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2779 u22 22) u62 62),(R (R Z7291 u82 82) u116 116),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4127 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,(R (R Z5359 u22 22) u86 86),Z969,Z969⟩,⟨Z2223,Z6598,Z2223,Z2223⟩,⟨(R u127 Z3051 127),(R (R Z7798 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4822,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1298,Z5516,Z1298,Z1298⟩,⟨Z2359,(R Z6834 u94 94),Z2359,Z2359⟩,(R u127 Z3257 127)⟩,⟨⟨Z491,(R Z4997 u76 76),Z491,Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5721,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨(R Z718 u94 94),Z5142,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1922 u97 97),Z6024,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2841 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩⟩,⟨⟨⟨Z146,(R (R (R Z4286 u22 22) u86 86) u106 106),Z146,Z146⟩,⟨Z1141,(R (R Z5379 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2249,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2249,Z2249⟩,⟨Z3100,(R (R Z7825 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),(R Z4913 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,Z5543,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6876,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z555 79),(R Z5023 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5748,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R Z2645 u116 116),(R (R Z7177 u82 82) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3585⟩,⟨⟨(R u79 Z747 79),Z5167,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1974 u104 104),(R Z6104 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2900 88),(R Z7487 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4733 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2267,Z6710,Z2267,Z2267⟩,⟨(R u127 Z3164 127),(R Z7852 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u28 Z1400 28),Z5577,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2479 u40 40),(R (R Z6964 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3359⟩,⟨⟨(R u15 Z622 15),(R (R Z5073 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,Z5805,Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3647⟩,⟨⟨(R u15 Z765 15),(R (R Z5316 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2104,(R (R Z6266 u40 40) u104 104),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7616 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25994 ok25994)
