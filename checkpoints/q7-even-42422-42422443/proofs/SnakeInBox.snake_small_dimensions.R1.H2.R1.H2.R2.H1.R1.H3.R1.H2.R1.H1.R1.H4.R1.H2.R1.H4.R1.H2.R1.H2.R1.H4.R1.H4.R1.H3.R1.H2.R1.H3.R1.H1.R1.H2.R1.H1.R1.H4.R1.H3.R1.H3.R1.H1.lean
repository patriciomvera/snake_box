import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s30408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 120953527566416) (lf 57349)) (node (lf 8781505959233624260750) (lf 9150503893848021368884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 105015709204536) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434528969722038816768052) (lf 9003001981259928535060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269899) (lf 136350381572124) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 8043708269816829296716) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 122609103372362) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 801734197529428010) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 7896017190651223769104) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 1135039062526099568) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 747672312182259720) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 891810588123512882) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 136354475212828) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1004400584578973734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 6567788569145960087572) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 103361341423676) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3178861) (lf 1099005860212703320) (lf 1335435)) (node (lf 102816619602099) (lf 1080987067951743028) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 1004423675799896124) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 801731998506172454) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 123156980588590) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 981897974504915022) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 122609640079442) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 846770194340085802) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416360585) (lf 1134986279256752144) (lf 12416360585) (lf 12416360585)) (node (lf 105565801365684) (lf 1004411577682149384) (lf 105565801365684) (lf 105565801365684)) (node (lf 7315726437) (lf 801715507710803976) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 846777892263657528) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 123158187737128) (lf 1368103) (lf 1368103)) (node (lf 127556637982856) (lf 122606687453222) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194347) (lf 6789203541226405904404) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 891820483728162884) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 4094074931) (lf 9298023806540972556346) (lf 4094074931) (lf 4094074931)) (node (lf 8929206034056095482002) (lf 1044957722250641476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 8560136018197622521894) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1225023081257508878) (lf 123157785894970) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16711622839) (lf 1135030265225117774) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 134155384815704) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 909820588586516522) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 123157382332444) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 1004393986301149204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 8117414143935113560072) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1098979471933440056) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999399) (lf 981902372551442472) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410282221707) (lf 1004418177033715754) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577312605488510992464) (lf 7453331363877431509012) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3490127) (lf 990899676335767620) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 9150512907644345892928) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 108858899685446) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315284664) (lf 1044926379995037734) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 131956429054064) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 1117024657037197396) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 6789068426640514777096) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 9003056036550084984874) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 981897974504865820) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 122605479264276) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 909801898767892488) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440941) (lf 882808888305942588) (lf 3440941) (lf 3440941))) (node (node (lf 499755) (lf 1116988373153251374) (lf 499755) (lf 499755)) (node (lf 59929625469003) (lf 1004413779524010034) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515)) (node (lf 3178841) (lf 1044943972449714246) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 90119) (lf 3260771) (lf 134148204101712) (lf 90119)) (node (lf 16174817425) (lf 1008919578308886580) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998018190) (lf 105015709368376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 6789167522324991524902) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624270987) (lf 102265520603176) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 963882476215369804) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486510676) (lf 122609640030288) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329366109) (lf 7305739408983605051434) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1499287) (lf 9150395787665754980368) (lf 1499287) (lf 1499287)) (node (lf 68723839311925) (lf 107764958093380) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 7231889363602151653384) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 97862441107506) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 837768490630152232) (lf 1319057) (lf 1319057)) (node (lf 13893165191) (lf 1004410480183771174) (lf 13893165191) (lf 13893165191)) (node (lf 1126030764498567338) (lf 7748380189865518874644) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440955) (lf 8560235109484052758588) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1099005860212736104) (lf 1089541)) (node (lf 102816619585683) (lf 9298276004821570879540) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222141603906) (lf 1004411581708681284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 7305739406784581795878) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 837768497676632116) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542185) (lf 1135020364117213262) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 1044957723190165586) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 7305793452179133595690) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101165808402580) (lf 1008926172962832400) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551150198964) (lf 945830694914506760) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852630117) (lf 7305739390291907379208) (lf 7852630117) (lf 7852630117)) (node (lf 3424531) (lf 882806687940509752) (lf 3424531) (lf 3424531))) (node (node (lf 10847144907794660253702) (lf 963882476215304232) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663051) (lf 1004403883382341674) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 801722103438393364) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 8560199085085080240196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 4094107701) (lf 1135009369000935482) (lf 4094107701) (lf 4094107701)) (node (lf 48933972369429) (lf 1099000917779185732) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950943288) (lf 882796791798988838) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715081) (lf 123158188548160) (lf 10805715081) (lf 10805715081)) (node (lf 16711688377) (lf 981902372551442516) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043788) (lf 122610311331932) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105583) (lf 93464394596394) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 102260219002908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559225) (lf 1004400583371014164) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 7453367386077380771848) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 101162318233656) (lf 3178789) (lf 3178789))) (node (node (lf 7046766601) (lf 131956428636200) (lf 7046766601) (lf 7046766601)) (node (lf 129207314768011) (lf 1044928579018416170) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194345) (lf 8117414150532183326740) (lf 16175194345) (lf 16175194345)) (node (lf 3260753) (lf 990899677409542212) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740061023700435124228) (lf 864780748316999696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134702859460757) (lf 123158187900992) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 111057050402890) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 810727101253779472) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 9150566962934502342742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 7748299118475156291592) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 828760195219259442) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1135020364117164060) (lf 1319055) (lf 1319055)) (node (lf 11953940565911115702338) (lf 122605479329812) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145191) (lf 74774039101448) (lf 16175145191) (lf 16175145191)) (node (lf 3408175) (lf 891816086218522684) (lf 3408175) (lf 3408175))) (node (node (lf 164933992415274) (lf 819754093865517108) (lf 164933992415274) (lf 164933992415274)) (node (lf 59929625468997) (lf 122607492595762) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 1044916484390387732) (lf 16846315699) (lf 16846315699)) (node (lf 3342681) (lf 111057922818122) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 9003002015344788996178) (lf 1106053)) (node (lf 131954281660560) (lf 981883680853753908) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843418129) (lf 1099000916973879352) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641205941) (lf 7453250308979743342630) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13758505099) (lf 15033720872) (lf 13758505099) (lf 13758505099)) (node (lf 7010591510958326464662) (lf 1135019264605585484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 189124053770324) (lf 122610311200848) (lf 189124053770324) (lf 189124053770324)) (node (lf 114852675792889672658419804) (lf 828755795830571050) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 9298023783451228373008) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 666607518017028104) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 7748398197666958622728) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 9002956961756329164850) (lf 3326211) (lf 3326211))) (node (node (lf 15101075617) (lf 963869282075574312) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 1004418176765280294) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 6567806583544469602324) (lf 8389533805) (lf 8389533805)) (node (lf 3375425) (lf 103361341489212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 172037) (lf 3506545) (lf 172037) (lf 172037)) (node (lf 8929061901273753084066) (lf 1008919578443104310) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 122608700489796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 8117396146029278461990) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 981884785264377910) (lf 13892706443) (lf 13892706443)) (node (lf 11511056563710617616424) (lf 9150548944137946316878) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956933029675162) (lf 1099000918718709842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 8117450191423830261802) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 105557411561500) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 990866691188293640) (lf 516151) (lf 516151)) (node (lf 958565) (lf 8560117987306438590472) (lf 958565) (lf 958565)) (node (lf 3293461) (lf 8560181064089500958776) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981531652258) (lf 113255335444520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 891817740988891178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 6936804515414115024916) (lf 16040714415) (lf 16040714415)) (node (lf 3260743) (lf 990899676335702084) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 4094074901) (lf 7600977398250670227520) (lf 4094074901) (lf 4094074901)) (node (lf 64327135158341) (lf 122608834707526) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 9002893904764476096550) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 123159128072270) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 1135024762163740756) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766861) (lf 127550597431391) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 1098971775352045610) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 123158187737116) (lf 270363) (lf 270363)) (node (lf 12953526433) (lf 1004406080929234964) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 882780301003620360) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1044936275868319800) (lf 3309861) (lf 3309861))) (node (node (lf 3959808043) (lf 810743596075876398) (lf 3959808043) (lf 3959808043)) (node (lf 8634058123378647646346) (lf 1099000916034355242) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986913395) (lf 7453367392674450538516) (lf 7986913395) (lf 7986913395)) (node (lf 3195219) (lf 1098986069003436100) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9731907719) (lf 95668450738204) (lf 9731907719) (lf 9731907719)) (node (lf 1098979476296319124) (lf 8043744292016778559552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151126) (lf 111057050468426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 1098969576328855590) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801187861) (lf 1134986279256293392) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026805) (lf 1135030265761988694) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709958095008) (lf 6272640657369000624136) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050873) (lf 846774592386596914) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 131948912214044) (lf 1269903) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 1044957719029415956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016101) (lf 1044909887320686600) (lf 16712016101) (lf 16712016101)) (node (lf 3195187) (lf 9002902924058358759484) (lf 3195187) (lf 3195187))) (node (node (lf 11142328850567594819598) (lf 1008908583192444980) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738507) (lf 122607492759602) (lf 14832738507) (lf 14832738507)) (node (lf 66528306159701) (lf 8117513229723985657876) (lf 66528306159701) (lf 66528306159701)) (node (lf 3473755) (lf 1044946171472969802) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1044956066809086040) (lf 1597573)) (node (lf 32439284441139) (lf 1135006070466052148) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716465226540220432) (lf 103360469008444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1135043461982863540) (lf 8560054953404329705510) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112159850840196) (lf 810743601377476654) (lf 112159850840196) (lf 112159850840196)) (node (lf 9076653868811560468630) (lf 1008926176989364300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 7248535632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 7231970447087142141994) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416376981) (lf 981863889644453904) (lf 12416376981) (lf 12416376981)) (node (lf 106115557187765) (lf 846751500964691976) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990851) (lf 765686710691774472) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 1098976173398786098) (lf 3227913) (lf 3227913))) (node (node (lf 434217) (lf 864791188308672552) (lf 434217) (lf 434217)) (node (lf 15637995657) (lf 1044926379995160614) (lf 15637995657) (lf 15637995657)) (node (lf 1957999) (lf 765693305882492948) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 9003002003250161090620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 1008923976489680950) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 122608700555332) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 7231970444888118886438) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 1135007172595253302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 9150566958536455831630) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294605) (lf 127558314950744) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 7453376411968333201450) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 95663149137948) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 74774039224328) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 7453331357280361742344) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 945857082321141816) (lf 3391773) (lf 3391773))) (node (node (lf 3825541159) (lf 1135020364117164072) (lf 3825541159) (lf 3825541159)) (node (lf 120410416455883) (lf 1004413778987139114) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 828743702544842772) (lf 62129856913489) (lf 62129856913489)) (node (lf 3195211) (lf 945863679793578052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 927847081992372288) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672078421) (lf 990900776048754758) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641238713) (lf 909818389563260966) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82814444134824463330082835) (lf 123159664943190) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001394393259) (lf 1135026961187029076) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553297944780) (lf 134148204101727) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023615) (lf 1098971775352111146) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 963882476215304220) (lf 221199) (lf 221199)) (node (lf 581699) (lf 1004411578487455764) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 882808886426894396) (lf 3309863) (lf 3309863))) (node (node (lf 837765199679471754) (lf 927837186387722286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140427) (lf 882803389875388466) (lf 51132727140427) (lf 51132727140427)) (node (lf 7718199347) (lf 8117450179329202356244) (lf 7718199347) (lf 7718199347)) (node (lf 3342675) (lf 108858899562566) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 105564055535644) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 1080987068757049408) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1044946171204460618) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 9003056034351061729318) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 7084360451406527102992) (lf 12147925139) (lf 12147925139)) (node (lf 4094124085) (lf 1080987070501879898) (lf 4094124085) (lf 4094124085)) (node (lf 843877) (lf 747672310303211528) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 7453367409167124955186) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 123159664312348) (lf 1564823) (lf 1564823)) (node (lf 1026932878448541828) (lf 1098959680724262932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742795) (lf 990866692060708872) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 945859281344397372) (lf 3359031) (lf 3359031))) (node (node (lf 11745419407) (lf 9150449850652492824628) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139655) (lf 882806688410271800) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 990873288056700948) (lf 68727329169461) (lf 68727329169461)) (node (lf 3244381) (lf 120952453791824) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 1098999263142838352) (lf 90117)) (node (lf 12953444497) (lf 927840484922605620) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998051014) (lf 122607895248952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676543674628493180980) (lf 9003056024455457079316) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1400971) (lf 138549404860444) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 1008919579919499340) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 1098989367538212938) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 9002812842170206535722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10256777044238822162438) (lf 8043591143241168617488) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 68723570860061) (lf 1135043460572610680) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976194) (lf 6567806576947399835656) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248821441) (lf 8560181060790966075442) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830097) (lf 138553498501148) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 1004403883113906214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 6936723450620822208532) (lf 16846250187) (lf 16846250187)) (node (lf 3326265) (lf 1098981670956695612) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597579) (lf 3195245) (lf 134148204101720) (lf 1597579)) (node (lf 133602945179827) (lf 1117015864970772532) (lf 133602945179827) (lf 133602945179827)) (node (lf 63227757764691) (lf 103361341546556) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 801732000385220646) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 123159127425102) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 990907373118521426) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 8117414162626811232298) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416458889) (lf 1008923973939544080) (lf 12416458889) (lf 12416458889)) (node (lf 1135012671898730676) (lf 909801897895477256) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7852597349) (lf 9002812823478508863496) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 9002857885863061717048) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 1116998268757737512) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556637982856) (lf 1098969576328912934) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194343) (lf 6936777493816350752788) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 891820484265033796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 3557187605) (lf 1008919578711539770) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076883) (lf 107764958199876) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 846767996659007526) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389081661512728584) (lf 1080966176089964602) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953526453) (lf 9150666037728258162766) (lf 12953526453) (lf 12953526453)) (node (lf 51132995575837) (lf 1044956066809110620) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 8560199070791429079082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 981886983751221386) (lf 1116991671687872540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96718788228421268288241696) (lf 765693306889125908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 8560136001704948105224) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 945857084065988664) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 123159664312360) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206375243915) (lf 122606955724842) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323242064) (lf 846758099175309332) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3178833) (lf 1044942872669519940) (lf 3178833) (lf 3178833)))) (node (node (node (lf 22541129293831) (lf 3441023) (lf 22541129293831) (lf 22541129293831)) (node (lf 103916265447573) (lf 9298086860234290741312) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 122608834936902) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521933496) (lf 91266713518118) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 136354475565176) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 1135039055815114836) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 6936642379230459625480) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 6936804531906789441586) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 123159127375900) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 945837291984273428) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 74772696924168) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3457325) (lf 9002893916859104002108) (lf 3457325) (lf 3457325))) (node (node (lf 892971) (lf 1008923975952810030) (lf 892971) (lf 892971)) (node (lf 51132727140421) (lf 97862910869554) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880275) (lf 9002902902068126203924) (lf 16577880275) (lf 16577880275)) (node (lf 3211609) (lf 9003056051943247773766) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 990907372917162066) (lf 155655)) (node (lf 12886327440) (lf 8855364995867386429492) (lf 12886327440) (lf 12886327440)) (node (lf 62127843434573) (lf 101162318291000) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104664576181) (lf 6936741474914936373286) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476885643) (lf 105564055535656) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669463) (lf 981896874993287244) (lf 135802102669463) (lf 135802102669463)) (node (lf 189121973370964) (lf 6376063056) (lf 189121973370964) (lf 189121973370964)) (node (lf 68727329366077) (lf 7453313361573549899818) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1761431) (lf 9297969740255699828752) (lf 1761431) (lf 1761431)) (node (lf 4362575901) (lf 120959097626716) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 7305676339897124077576) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1044932977064804402) (lf 3219847) (lf 3219847))) (node (node (lf 1581217) (lf 864790088797028392) (lf 1581217) (lf 1581217)) (node (lf 15503909063) (lf 1004411579695415334) (lf 15503909063) (lf 15503909063)) (node (lf 7584194667) (lf 747678907909849108) (lf 7584194667) (lf 7584194667)) (node (lf 3473723) (lf 9002956967253887303740) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 133603213631667) (lf 864791189650931766) (lf 133603213631667) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 909834883244310596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 828753596270444582) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 123157383241780) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023605) (lf 8043744299713359953998) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855771) (lf 115455969452114) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 7453367404769078444074) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101165137297544) (lf 1117015862554853392) (lf 101165137297544) (lf 101165137297544)) (node (lf 138551351550132) (lf 1004418174752014344) (lf 138551351550132) (lf 138551351550132)) (node (lf 7315693637) (lf 7453313342881852227592) (lf 7315693637) (lf 7315693637)) (node (lf 3490067) (lf 882806689282687032) (lf 3490067) (lf 3490067))) (node (node (lf 10847144912192706764806) (lf 123158993141800) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50033081278475) (lf 882810541734133802) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 8560090972305744085012) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 909834884116725828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 3825639445) (lf 1008923976758116410) (lf 3825639445) (lf 3825639445)) (node (lf 51132995625029) (lf 909835982755938374) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 7748515307749944885286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187977) (lf 1080969474624847936) (lf 1187977) (lf 1187977)) (node (lf 1116998273120780468) (lf 123159664312404) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839352759550854397980) (lf 1098999263142838335) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105567) (lf 990885382684540970) (lf 2105567) (lf 2105567))) (node (node (lf 10478164998020239958042) (lf 123157785034780) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 141300197728441) (lf 828743701672427540) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 882780299124572168) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 1098979471933505592) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 136354475212840) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478226456770) (lf 1044957720505810986) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952553) (lf 8560136008302017871892) (lf 17248952553) (lf 17248952553)) (node (lf 3293521) (lf 9003002007648207601732) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188972292462395396) (lf 123156242235408) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846777897163571348) (lf 1080969471202066496) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 122609103142986) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 990883183661350950) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 864770297587531792) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 9298140915524447191126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 666607517547266056) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 9002839868166017318962) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 117653516222492) (lf 1564833) (lf 1564833)) (node (lf 11953868503918561476612) (lf 990873288258060308) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016103) (lf 1098953083654373384) (lf 16712016103) (lf 16712016103)) (node (lf 3440943) (lf 8117459208518689669180) (lf 3440943) (lf 3440943))) (node (node (lf 1433647) (lf 7896026217641687826484) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 1004423675128807474) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16309182643) (lf 81371108868116) (lf 16309182643) (lf 16309182643)) (node (lf 3359067) (lf 1098989367538090058) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 1044950569519480914) (lf 1138821)) (node (lf 131954281660560) (lf 123157382594612) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513271052884099148) (lf 882808887433527356) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 139104664461493) (lf 765703201487142950) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758505093) (lf 131952334995496) (lf 13758505093) (lf 13758505093)) (node (lf 9076653869361651925158) (lf 1008923977966075980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 127550328922192) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 8117396148228301717546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 927820693713305616) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 1004384089891045384) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 765686709349597192) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1098976173398622258) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 981883680853491752) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 91265841168422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 6789167512429386874900) (lf 7584194637) (lf 7584194637)) (node (lf 3408193) (lf 1098981670956761148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 981884780365381686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120410953375891) (lf 945863680263340100) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 123157517459510) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242404404) (lf 9298122896727891165262) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956933029609626) (lf 120952655151192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 8560172049193664806954) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959660571) (lf 5637472284) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 1004423672310235144) (lf 516143) (lf 516143)) (node (lf 827461) (lf 828737105475076104) (lf 827461) (lf 827461)) (node (lf 3326229) (lf 891813888537444408) (lf 3326229) (lf 3326229))) (node (node (lf 1035923583015338118) (lf 963883575726948392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1004411579963850794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 7231952420594004721684) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 1044942872669454404) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 7852236853) (lf 918839882737614912) (lf 7852236853) (lf 7852236853)) (node (lf 46734814781461) (lf 1004418178912763974) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 891803991053746214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 123159128334414) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 123159932780628) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218701) (lf 127558314983528) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056415) (lf 990885382684606506) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 1135012667535654940) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 882786897200971796) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 9002893888271801679880) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 9003056044246666379320) (lf 3326245) (lf 3326245))) (node (node (lf 102816082649227) (lf 1008905284254859310) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 1004403883919212594) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255348851) (lf 882786896194338836) (lf 8255348851) (lf 8255348851)) (node (lf 3227987) (lf 909835981749305414) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122439) (lf 98966985670684) (lf 1122439) (lf 1122439)) (node (lf 1098981675319574676) (lf 1008923977160769600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038389123694614) (lf 122609103208522) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599019) (lf 8560280133385698639910) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981059645553156114) (lf 918813493921382416) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362575931) (lf 9150666042126304673878) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 6789149491433807593480) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 8560136024794692288562) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 136347495596060) (lf 1564827) (lf 1564827)) (node (lf 15369609413) (lf 81371108990996) (lf 15369609413) (lf 15369609413)) (node (lf 16712081641) (lf 74774039166984) (lf 16712081641) (lf 16712081641)) (node (lf 3277107) (lf 909830484728037436) (lf 3277107) (lf 3277107))) (node (node (lf 11745452199) (lf 9150422829054728552500) (lf 11745452199) (lf 11745452199)) (node (lf 14832738501) (lf 1098983324385181746) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867093) (lf 8560235087493820203028) (lf 68727597867093) (lf 68727597867093)) (node (lf 3490139) (lf 115454627168336) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 120953527566424) (lf 1138823)) (node (lf 11289920815357227335731) (lf 1008923976355463220) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1513271052884099088) (lf 1004418178241675324) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1117027414004498612) (lf 765703203366191142) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13691388042) (lf 819750800632234030) (lf 13691388042) (lf 13691388042)) (node (lf 1515577) (lf 1080987069562355788) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 134148203995216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 7305757423382114566186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416376969) (lf 123154966675472) (lf 12416376969) (lf 12416376969)) (node (lf 139101174472891) (lf 1004406080123928584) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 9002776794681489833992) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 846777890384609336) (lf 3293449) (lf 3293449))) (node (node (lf 335877) (lf 123157516566568) (lf 335877) (lf 335877)) (node (lf 15637979273) (lf 1044957720237375526) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 765693306419363860) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 1044938474891575356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 3825639475) (lf 1008926175512969270) (lf 3825639475) (lf 3825639475)) (node (lf 981902380672499858) (lf 990899676537126980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 7305757421183091310630) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 864793393975787578) (lf 1187857) (lf 1187857)) (node (lf 136901614297269) (lf 9298140911126400680014) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605909) (lf 7248535640) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 891806190077001770) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 837768490630152220) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1098953083654496264) (lf 1564847) (lf 1564847)) (node (lf 134155989721284) (lf 846751502105542664) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440925) (lf 101160975990840) (lf 3440925) (lf 3440925))) (node (node (lf 2751782921) (lf 117653516222504) (lf 2751782921) (lf 2751782921)) (node (lf 129206509478091) (lf 105014769614890) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722695761) (lf 9002839851673342902292) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244363) (lf 8117513256112264724548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025331) (lf 7896134310629814681664) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133264076821) (lf 1004423676470984774) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956185273) (lf 909818391442309158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 123159665205334) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393243) (lf 131956428636244) (lf 138001394393243) (lf 138001394393243)) (node (lf 138553499295948) (lf 134155384815724) (lf 138553499295948) (lf 138553499295948)) (node (lf 1958111) (lf 8560280135584721895466) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 123158993141788) (lf 778267) (lf 778267)) (node (lf 614467) (lf 909808494965243924) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 891787500258377736) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 7748515319844572790844) (lf 3326247) (lf 3326247))) (node (node (lf 1053944579064422562) (lf 963865983540953134) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162635) (lf 1004410480989077554) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 8560172037099036901396) (lf 16577896691) (lf 16577896691)) (node (lf 3408215) (lf 990900775847395398) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 113260637044764) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 1117015865776078912) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1044957722653294666) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 1098969576329019430) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925125) (lf 7527082309176361648144) (lf 12147925125) (lf 12147925125)) (node (lf 33539064504349) (lf 1117015867520909402) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 747672310840082440) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 882803388868755506) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 1080981565829988380) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1099000914557960212) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1044909887589253128) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 103359999246396) (lf 3424567) (lf 3424567))) (node (node (lf 16040452263) (lf 9298023803242437673012) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644899552838074382) (lf 1004410481391730744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676557187077582389332) (lf 1044916484390453268) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3277149) (lf 127550328864848) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 127550597431376) (lf 155653)) (node (lf 16174817455) (lf 7896134304032744914996) (lf 16174817455) (lf 16174817455)) (node (lf 999912930287337614) (lf 990893079467360312) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187076642734132) (lf 1098959680724369428) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1663115) (lf 95668450738216) (lf 1663115) (lf 1663115)) (node (lf 135802102669491) (lf 9150512914241415659596) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 6936804527508742930474) (lf 2072701) (lf 2072701))) (node (node (lf 1237139) (lf 1008905282241593360) (lf 1237139) (lf 1237139)) (node (lf 4362575925) (lf 105013293342740) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 6789167505832317108232) (lf 1892581) (lf 1892581)) (node (lf 9482761497348356702400) (lf 9002902918560800620594) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 4362346525) (lf 123156979630120) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 846767995786592294) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 7231871355800711905300) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 945859281747066940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1044956067077619804) (lf 1335443)) (node (lf 102816485367955) (lf 1135030263480287284) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026216531) (lf 1099000917242314812) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 9002812839971183280166) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 1116988376039227438) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 1080977167783460942) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1004423677276291154) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 8560136020396645777450) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828750302433935496) (lf 9150548910053085855760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1135012671898730676) (lf 105012487913480) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7047258181) (lf 6936804508817045258248) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 882806687403638840) (lf 3490065) (lf 3490065))) (node (node (lf 56628540153895) (lf 1135012667535654952) (lf 56628540153895) (lf 56628540153895)) (node (lf 15570878600) (lf 1099000915765919782) (lf 15570878600) (lf 15570878600)) (node (lf 16175194319) (lf 7231925398996240449556) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 909834882237677636) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 7852171315) (lf 981886979388637242) (lf 7852171315) (lf 7852171315)) (node (lf 48933972369477) (lf 107759388057668) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 9002857875967457067046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1225023081257508872) (lf 1135009371618508858) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 136902151184565) (lf 9298239990318203011150) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718556701) (lf 1044957723861254236) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 909820590465564714) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1135006070465789980) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 1004396185324437524) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108203214782563847118569510) (lf 846751503984590856) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490079) (lf 9002956965054864048184) (lf 3490079) (lf 3490079))) (node (node (lf 3825541129) (lf 1080981565829988392) (lf 3825541129) (lf 3825541129)) (node (lf 129207314800843) (lf 990885382885965866) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323209296) (lf 7748479269057321205780) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3211601) (lf 107759388000324) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134702859493557) (lf 963875879145603136) (lf 134702859493557) (lf 134702859493557)) (node (lf 51132995510293) (lf 1098987168514957382) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186360) (lf 1098969576328790054) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 138553498820732) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 1008926177660452950) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 7231790284410349322248) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 828760193340211250) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 1080977167783411740) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 1004418175557320724) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 990866690986868744) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506477) (lf 891816085681651772) (lf 3506477) (lf 3506477))) (node (node (lf 7315365931) (lf 1008926174976098350) (lf 7315365931) (lf 7315365931)) (node (lf 59928820162629) (lf 122607492530226) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880243) (lf 9002920916466635718676) (lf 16577880243) (lf 16577880243)) (node (lf 3227993) (lf 111056580640842) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 115455969394770) (lf 155659)) (node (lf 16107700398) (lf 9150512901047276126260) (lf 16107700398) (lf 16107700398)) (node (lf 44535523155985) (lf 122607895412792) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028069) (lf 7231889380094826070054) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 112161125400616) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 123158993207372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248486510676) (lf 14965997648) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329235005) (lf 828755795293700138) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 864770298930003984) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 12818677855) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 7453250292487068925960) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 97863783284786) (lf 3285391) (lf 3285391))) (node (node (lf 1843361) (lf 918833285130780712) (lf 1843361) (lf 1843361)) (node (lf 14430036103) (lf 1004413778718703654) (lf 14430036103) (lf 14430036103)) (node (lf 7584194661) (lf 747678909252026388) (lf 7584194661) (lf 7584194661)) (node (lf 3506491) (lf 990895278289256508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (node (lf 133603213598867) (lf 9150449851752004452406) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438002440724053245970) (lf 1004413780731969604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 7748461264554416341030) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 837769597188259894) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 1008923978100293710) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 122609640243282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975676) (lf 882798990822244394) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165808402568) (lf 1135030261064368144) (lf 101165808402568) (lf 101165808402568)) (node (lf 532543) (lf 74773166751752) (lf 532543) (lf 532543)) (node (lf 893029) (lf 828737103596027912) (lf 893029) (lf 893029)) (node (lf 3178773) (lf 9002893914660080746552) (lf 3178773) (lf 3178773))) (node (node (lf 127005875364007) (lf 1080976068271767592) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174300683) (lf 882798991828877354) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911055) (lf 801722104780570644) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 945863679390908484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 7852204085) (lf 1117015865373425722) (lf 7852204085) (lf 7852204085)) (node (lf 64327672045651) (lf 1004413780866187334) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 882796792335859750) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319057) (lf 1135012670153392192) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 1080981565829988436) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 1098999263142862940) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 1044928579018293290) (lf 2105535) (lf 2105535))) (node (node (lf 10478164998020038606868) (lf 1135009369000722460) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559201) (lf 1004403881905946644) (lf 12953559201) (lf 12953559201)) (node (lf 15638257831) (lf 7748515291257270468616) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 8560280143281303289912) (lf 3227941) (lf 3227941))) (node (node (lf 10920940896786378440712) (lf 138553498501160) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8043708269824413548682) (lf 93465736896554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753663541480) (lf 846758101054357524) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342673) (lf 1044942872938086468) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188972292932182022) (lf 1134996725959720976) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1098981675520925874) (lf 1116998268757901376) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106587207) (lf 945866978798223434) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 1044926379995103270) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 79170474573840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1080987070233444438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474209) (lf 666607518889443336) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658034753) (lf 7231970451485188653106) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 119852807913500) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 1004423673115541524) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803301) (lf 945830695786921992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 8560181066288524214332) (lf 3457327) (lf 3457327))) (node (node (lf 11142112669538808283150) (lf 1008906384169156660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793849541) (lf 1044957721042681906) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056519836713138) (lf 1098959680724140052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391835) (lf 990902974870650954) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 9003056058540317540434) (lf 1204357)) (node (lf 16107700368) (lf 1080962874132299828) (lf 16107700368) (lf 16107700368)) (node (lf 1513254010252525584) (lf 1004410481660166204) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1135043461982863588) (lf 765703202024013862) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9664807044) (lf 136350381572136) (lf 9664807044) (lf 9664807044)) (node (lf 9076653869361651925142) (lf 9150548943038434689100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 127558314950736) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8560118005998136262698) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 1008919575892967440) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 1004393985495842824) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 8117333079141820743688) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 9003001997752602951730) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 123157382332456) (lf 1400995) (lf 1400995)) (node (lf 15637995717) (lf 122606687289382) (lf 15637995717) (lf 15637995717)) (node (lf 8389501005) (lf 6936741465019331723284) (lf 8389501005) (lf 8389501005)) (node (lf 3440961) (lf 8560280145480326545468) (lf 3440961) (lf 3440961)))) (node (node (node (lf 565253) (lf 3178869) (lf 565253) (lf 565253)) (node (lf 8929061900174174208146) (lf 123157516812342) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605092909203) (lf 1004418178778546244) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 828753598149492774) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 11511308765289750364200) (lf 1008926177123582030) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956382669815962) (lf 122610311200856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204125884) (lf 882798992701292586) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107144219) (lf 15032713244) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 1044957718224109576) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 7231970428395444469768) (lf 16443580645) (lf 16443580645)) (node (lf 3227927) (lf 8560199078488010473528) (lf 3227927) (lf 3227927))) (node (node (lf 1035927981061849222) (lf 123159127375912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233316286277107722) (lf 909832139498405930) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 828743700665794580) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 107759387934788) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 7852171285) (lf 7896125303430559924288) (lf 7852171285) (lf 7852171285)) (node (lf 64327135158293) (lf 108858027212870) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 8560181054193896308774) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570224147) (lf 119857706909780) (lf 5570224147) (lf 5570224147)) (node (lf 138001394393267) (lf 1080983764853276756) (lf 138001394393267) (lf 138001394393267)) (node (lf 123160135155916) (lf 1099005860212703327) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023663) (lf 1044928579018358826) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 927853678659469340) (lf 778273) (lf 778273)) (node (lf 9445602264933595545760) (lf 1004410478975811604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 7453376393276635529224) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1098979471933669432) (lf 3162407) (lf 3162407))) (node (node (lf 129205167055019) (lf 9150395804158429397038) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 846774592856358962) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 7748515297854340235284) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 108857557385286) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122437) (lf 100066497314844) (lf 1122437) (lf 1122437)) (node (lf 1098981675520925844) (lf 8855401031261475225664) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804116164807) (lf 990902975072010314) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 990883184735125542) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645083369476) (lf 927820693310341136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026781) (lf 9298239994716249522262) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 6936723444023752441864) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 846774593728774194) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 138546787287068) (lf 1826971) (lf 1826971)) (node (lf 13758931077) (lf 122605479493652) (lf 13758931077) (lf 13758931077)) (node (lf 1117024664621465828) (lf 1098953083654438920) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 8560199080687033729084) (lf 3309875) (lf 3309875))) (node (node (lf 11745452175) (lf 864790090139303988) (lf 11745452175) (lf 11745452175)) (node (lf 120960038027460) (lf 1099000916571226162) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867061) (lf 945837292856688660) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539291) (lf 1044950569250865232) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1098999263142838360) (lf 1204359)) (node (lf 11289920813158069854226) (lf 1008926175378751540) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1513271052884082704) (lf 122608163684412) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1135041812513980596) (lf 9002776811174164250662) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13691338884) (lf 837765199141748782) (lf 13691338884) (lf 13691338884)) (node (lf 35737953558581) (lf 1135030265090900044) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 134155384815696) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 7453331375972059414570) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805747849) (lf 1080943082922999824) (lf 10805747849) (lf 10805747849)) (node (lf 139100906021045) (lf 882780300131205128) (lf 139100906021045) (lf 139100906021045)) (node (lf 8929278100447367282850) (lf 6936777487219280986120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 846777890921480248) (lf 3326217) (lf 3326217))) (node (node (lf 827433) (lf 1116992771199516712) (lf 827433) (lf 827433)) (node (lf 15570878660) (lf 105014501408806) (lf 15570878660) (lf 15570878660)) (node (lf 7584210991) (lf 765693307761541140) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 9003056046445689634876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3342709) (lf 1220741) (lf 1220741)) (node (lf 31339638579221) (lf 864793388674187322) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771729391762) (lf 1004423676336767044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 846767994779959334) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 927843788759089210) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953526455) (lf 1080987069696573518) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 14966161496) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 8560181056392919564330) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 864790088797028380) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1099000913752653832) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7748479262460251439112) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 1044936275599687736) (lf 3473693) (lf 3473693))) (node (node (lf 7046766631) (lf 15033073704) (lf 7046766631) (lf 7046766631)) (node (lf 113813212455051) (lf 93464864358442) (lf 113813212455051) (lf 113813212455051)) (node (lf 70926084186193) (lf 7231970434992514236436) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342667) (lf 945863681135755332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 103915996995733) (lf 8043708263219759530048) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610181) (lf 1044943972181205062) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284712) (lf 945847186716491814) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10403094675) (lf 123159933378650) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 136354475212884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 6272559592575707807752) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 990885383758381098) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 113255335444508) (lf 188431) (lf 188431)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 909801896888844296) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457321) (lf 882808886963765308) (lf 3457321) (lf 3457321))) (node (node (lf 1053937981793255562) (lf 981880382318870574) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 1004411580500721714) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 882786898073387028) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 108858899628102) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9814001136677396004875) (lf 15033720860) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 93696104730989123407855638) (lf 1135030264285593664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 111063493083210) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 6789203553321033809962) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 7600869285471334072336) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860085) (lf 1135030266030424154) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 8117315064743311228936) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 882803389405626418) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 123159932780572) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 860280998456541222) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 1098953083654602760) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 990895278289190972) (lf 3522871) (lf 3522871))) (node (node (lf 16040452239) (lf 7600977391653600460852) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717255) (lf 1004411580903374904) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389300) (lf 81371108933652) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3293533) (lf 7248478288) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 548869) (lf 3228003) (lf 1099005860212703312) (lf 548869)) (node (lf 16174669969) (lf 8043708256622689763380) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998050958) (lf 1004423675531460664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 6567806593440074252326) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 100066497314856) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 9298086866831360507980) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 115455096930384) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889558125) (lf 7231952432688632627242) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237127) (lf 8855247882485865283600) (lf 1237127) (lf 1237127)) (node (lf 35738221977629) (lf 105015977697340) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 6936741458422261956616) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 9002920932959310135346) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 819754091852234792) (lf 4362346513) (lf 4362346513)) (node (lf 15503843527) (lf 882796792805621798) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 747678907372978196) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 8117513251714218213436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9003056064037875679324) (lf 7158066364012550996100)) (node (lf 133603213615283) (lf 9150666023434607001652) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618214931) (lf 891820484734795844) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 7231952430489609371686) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 1135002774548742190) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 1117005965339295822) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 1044950569250971730) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224522429) (lf 846770195682263082) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87970997764232) (lf 9298122862643030704144) (lf 87970997764232) (lf 87970997764232)) (node (lf 138551351550138) (lf 74773166686216) (lf 138551351550138) (lf 138551351550138)) (node (lf 860261) (lf 7231952413996934955016) (lf 860261) (lf 860261)) (node (lf 3522833) (lf 7748515317645549535288) (lf 3522833) (lf 3522833))) (node (node (lf 10846928735012546469894) (lf 927853678659469352) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 15570862216) (lf 1004400584847409194) (lf 15570862216) (lf 15570862216)) (node (lf 16175194287) (lf 801722102901522452) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 909834882774548548) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 123157785247802) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610195) (lf 1098986069003329604) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943320) (lf 7453367402570055188518) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1187983) (lf 927847087293972544) (lf 1187983) (lf 1187983)) (node (lf 16711622837) (lf 9298276019115222040654) (lf 16711622837) (lf 16711622837)) (node (lf 68725718491165) (lf 120953527591004) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 945849385739747370) (lf 2105591) (lf 2105591))) (node (node (lf 10478020867438799962132) (lf 864793387331960860) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806492703664705568800) (lf 801722103908155412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 9002857859474782650376) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1044936275599753272) (lf 3522847) (lf 3522847))) (node (node (lf 7046897705) (lf 123159932780584) (lf 7046897705) (lf 7046897705)) (node (lf 120410416439435) (lf 1004423674591936554) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132188991568) (lf 846758099712180244) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3244369) (lf 1098986069003272260) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188959098322862084) (lf 783715955024183312) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702591025301) (lf 981890277923520576) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045589) (lf 1099000917913403462) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180968632) (lf 945847188461338662) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 1135039058432458864) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 8855419057754612645974) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 666607517010395144) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 828760193877082162) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 1117005965339246620) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 81370236518420) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1044909887320621064) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 7748524327043827548220) (lf 3359023) (lf 3359023))) (node (node (lf 892989) (lf 7084369478396991160372) (lf 892989) (lf 892989)) (node (lf 59929625501773) (lf 1004418177570586674) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846315731) (lf 81369766690836) (lf 16846315731) (lf 16846315731)) (node (lf 3277145) (lf 990902974870585418) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424615) (lf 1098993765584666706) (lf 9518817189505810874372)) (node (lf 16107552912) (lf 963869282075836468) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 1098979471933562936) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028021) (lf 7305676356389798494246) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624500363) (lf 119857706909736) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1080976068271833164) (lf 135801968418983) (lf 135801968418983)) (node (lf 189124053770326) (lf 120952655151184) (lf 189124053770326) (lf 189124053770326)) (node (lf 68726792364093) (lf 7748461266753439596586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 1008911879311458320) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 134153237332063) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 765686708812726280) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1098976173398556722) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 98961684070440) (lf 15100813457) (lf 15100813457)) (node (lf 15503777927) (lf 122606687223846) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930637) (lf 9002758786880050085908) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 1044938474623008828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 7896134305132256542774) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020455122562727954) (lf 107758515519556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 828753596807315494) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023593) (lf 8855401038958056620110) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1098993765584724050) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 882798991359115306) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165808386184) (lf 98959536488476) (lf 101165808386184) (lf 101165808386184)) (node (lf 516155) (lf 122604674023432) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 828737104132898824) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 891813886658396216) (lf 3277077) (lf 3277077))) (node (node (lf 819750800901554310) (lf 1135019264605519912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918146) (lf 1004410480452206634) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 9002812830075578630164) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 107758045757508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 1135030263882940474) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995624981) (lf 108858027147334) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554793) (lf 882796793678037030) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 123158993854540) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 1117010363385823316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1099000919389798492) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 93465736773674) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020239958036) (lf 105558753935388) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17248559293) (lf 846758100181942292) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 882780299661443080) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 990893080339775544) (lf 3260709) (lf 3260709))) (node (node (lf 1400875) (lf 1135039055815114792) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1098971775352168490) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 9002857866071852417044) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 9003056050843736145988) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188972292932182020) (lf 10939072540) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 9002857885867424759956) (lf 1135012667535818816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1004418179181199434) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 91266713583654) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 123154966216720) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1117015867252473942) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 9002677715489687502856) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969217) (lf 846774591849726002) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 15033073692) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 1044916484390510612) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 9002956938666584981512) (lf 16175145189) (lf 16175145189)) (node (lf 3162419) (lf 891816087560699964) (lf 3162419) (lf 3162419))) (node (node (lf 11142328850567594852366) (lf 7084387492795500675124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980293) (lf 97863783407666) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 945837291514511380) (lf 2007157) (lf 2007157)) (node (lf 3440987) (lf 111057922883658) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1098993765584830546) (lf 1335429)) (node (lf 1466419) (lf 1116991671688134708) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220432) (lf 1004411581171810364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9298276040563618513076) (lf 8117333095634495160358) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112159850840196) (lf 138549404860456) (lf 112159850840196) (lf 112159850840196)) (node (lf 9076653869361651826838) (lf 9298122895628379537484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 12818677840) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 828755797172748330) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659209) (lf 963849490866536464) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 1004400582565707784) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 8560054936911655288840) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 9003056040948131495986) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1135006070465789992) (lf 1466531) (lf 1466531)) (node (lf 13356277897) (lf 1004423674323501094) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630988) (lf 7231889370199221420052) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473729) (lf 990895279363031100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122437) (lf 3195253) (lf 1122437) (lf 1122437)) (node (lf 8929061901273685835922) (lf 8043744286519220420662) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361344659) (lf 107758515585092) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 9002839861568947552294) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 1116992774085738550) (lf 13892968591) (lf 13892968591)) (node (lf 106115288719541) (lf 8855419053356566134862) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 127550328922200) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 9002893906963499352106) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 138546786926620) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 105012488142856) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 7305757404690416893960) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 909828287046959160) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 1117005965339246632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 909820589593149482) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946257) (lf 828743701202665492) (lf 62129856946257) (lf 62129856946257)) (node (lf 3162443) (lf 1098986069003206724) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447603) (lf 1008918479602548800) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133264076869) (lf 122608834773062) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283577) (lf 891803992932794406) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570453523) (lf 15033720916) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 1117012562409111636) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295962) (lf 1099005867393450088) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023647) (lf 93465736839210) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 112155823800348) (lf 221207) (lf 221207)) (node (lf 565315) (lf 891794096455729172) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 891787498379329544) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 7453367414664683094076) (lf 3211559) (lf 3211559))) (node (node (lf 129204361715851) (lf 864786791604420654) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535388921925) (lf 1004406082942500914) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679219) (lf 882786896731209748) (lf 7852679219) (lf 7852679219)) (node (lf 3293523) (lf 1044943972181082182) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1187977) (lf 102265520603164) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 1008926176184057920) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1004423676739420234) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1044926380263669798) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645553156100) (lf 123154966315024) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 68723839311931) (lf 9298276023513268551766) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 7305658325498614562824) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050817) (lf 9002857882564526833714) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 981902372551442460) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 1098983322371915796) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 909830486070214716) (lf 3326259) (lf 3326259))) (node (node (lf 16040452267) (lf 1008911881727377460) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1004406083345154104) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 9002956945263654748180) (lf 66528305913909) (lf 66528305913909)) (node (lf 3178845) (lf 115455969345616) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 127550597431384) (lf 1204363)) (node (lf 11289920815357093109778) (lf 9150566944242804670516) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1728595) (lf 990895278490615868) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 6936777503711955402790) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13691388036) (lf 95668451049518) (lf 13691388036) (lf 13691388036)) (node (lf 31339772813353) (lf 963883575726997582) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139091) (lf 115455096979538) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 846770193803214890) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416458901) (lf 1116971880478834704) (lf 12416458901) (lf 12416458901)) (node (lf 139101174472885) (lf 1004410478170505224) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 801715505831755784) (lf 1876069) (lf 1876069)) (node (lf 3440907) (lf 8560136028093227171896) (lf 3440907) (lf 3440907))) (node (node (lf 1315106070263562244) (lf 123157785034792) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13289160840) (lf 91266713640998) (lf 13289160840) (lf 13289160840)) (node (lf 7449731119) (lf 9002776801278559600660) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 1098981670956924988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 64325255864371) (lf 1008911882130030650) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 1044942872669577284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 846767995316830246) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1225023080250851336) (lf 102265520816186) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 136902151184567) (lf 1117015866715603022) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398229021) (lf 134148203995224) (lf 51133398229021) (lf 51133398229021)) (node (lf 974943) (lf 891806191956049962) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 98961684070428) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 747678908379611156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 846751502642413576) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 101162318168120) (lf 3490077) (lf 3490077))) (node (node (lf 31338833174537) (lf 136347495596072) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314784459) (lf 945849386612178986) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 7305757411287486660628) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 9002956971651933814852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859460787) (lf 1008919579114192960) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972254741) (lf 1044957722384859206) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812360888) (lf 91265371340838) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 123159933640794) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 138553498501204) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 6567707497755597504520) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 1044928579286925354) (lf 1827007) (lf 1827007))) (node (node (lf 778263) (lf 963883575726948380) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 81370236452884) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 8560199052099731406856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391789) (lf 8560172059089269456956) (lf 3391789) (lf 3391789))) (node (node (lf 1053944578863022218) (lf 123156979941422) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 909824987639660594) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547)) (node (lf 3490135) (lf 1098987168514900038) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1171595) (lf 131952334995484) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407757334) (lf 927853679062138956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 111057922941002) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 7231925411090868355114) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 810727103401459728) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1117024664016584816) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 9002893911361545863218) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 131956428636188) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 1004396186532397094) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 6272640663966070390804) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 1044938474622943292) (lf 3178809) (lf 3178809))) (node (node (lf 131403384971407) (lf 1008918478797242420) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 1004418177973239864) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582258228) (lf 1098959680724205588) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3318163) (lf 134148203937872) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p30408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a46c54d8588c211746c24d89a27636242348e4aa27711542288d84a273042c89247418f3a1d0209bc1370cde108424c51378312049289ac67705cd44ce24389c2a263168c2d0851ca25f0ce4084829090872114421512d8a9a15d2895c51d0aea027c82b51298ede1e7a7dfcddf1f8e11247df51278d8e1b3c35550db86ae00cc07a90db06dd10f62f5843ca24b13a431a838b0905448e274861f221a18d424151219b1e39a42298e50a23f2dec6588453189144760c68128887b03ac21e511b826a108424b511986c6161c28e5117807a418a279c4e5031a1bd4279506b807e41aa174c33705d1445621f8439021e120a1bcc3ed06f1444e070843ea22308dc01381d3027a0baa887c6c90d61443602881b4a217139c2748438a21315542a886e09f0f0d94070843c828b05147c351078cee0ba27c3cf8708923e320a2c45b089e05147c250578de6415a882c6f706a9440e1b2843ca203207438dc7ff0e3543fe0c4812ca1fb042414b50fb832615340d850f9866a062c18f8354a1ef028c0f842eb866e0baa87ac3370cee0baa879c587011e077a878c6e50bea1a52877c5af0b561472246c46d09190dae1ab836a89ef1bfc27b50ed8a4a0dba875c6cf0d8a1992874c6e70d29439e0858480a1cb05940b78126a1c714ac1b847a78ffe1e9a870c16502de04b2398c7ff0e61437e2e585c90dc14376354829ea1b71ea4399c78f0e65187e2ab861ea1b303c40a4440789ca02b420350d7866a1c0c0c88354a1ab1c0c27a50d38dee1ac2868c59d0666028c0f7482b90a6215441550cf8b3a16442e150cd8dd20d0a865c35707ca14ac1b650c98bae118406890c781ea0874862c76f0e59430e04f86f10dc143061b084eb09d20e4a85dc703217542fe329865b0dc142f623080f48edf21343b74a9d8b22164c54e50bb89ca064427b4e27838a06ec71350b98a6214b47e8412f825e3ed42979008825f14a42958fb6825704ac0b3812ea16f03ac220427d866209f285ac02f06da019c859c70f0f4142c6017836ca15f0d8402b80b7072506ce0c9805d03f606ca856c2810c3d42ae7d783e91ff10f3604283cc8ecf217c3b3473990aa1ce2854c18b214f042c09650958c4a425204fc6730ce2147204dc09b0026027a852c1930365428e04283ce8c3f064c30f43cb8b060f3c1e580210cf21472850cd4b1ad20f7c6ae509f8a6a19642ba509d82b2030284dc13509351ad627580b70d69426604283d0a12b0cc40d1859d03e2057413f508b8312049c042907d807a411c01350778212062c15e812ca0e70cdc33f90578b421b827a5c4e7066e1a043704f298bd603ac1194e918bb61474315861a8eb7149c0cf47558a86012c1c147178e961c3e42787168e133d2438481e71e3a1d54286850b0a0e300460181e320e6415c8458e911c5e077416b81bb03ea34bc01b90810eb51c263848f470a6e3ca47a490770e123d1c3a8870f0f4e14dc7948357006a147c1b64ee781be40c23aac7091e8e14dc79480350a6a3d2c7a4851f0a1a141c0cf81e320e641f2384cf49212234bc84a8e2f008a15040e4802d0a1a141c0f190731d223b9c0ee874903d61c243aa81a8a12f011c03550959e92415e286850703c641cc82b8e908ccf19dc37046638cce1b1c33150938de61aaa848cf4920e641fa847c68908ce180a845c50d0a0e078c845508d806e032c04c507f806e41fa845c1df1d2142260659062a10f1e8c412c83f104942162da820ea107004483f50818192025283fc0cb01293b9e7738f4b0a3e14342838f49037a067c0f1907d83ce091483e8e90a0f7078c748507984a61a2c3014ee79e9241e483d85391e5200d47a4851f0a1a142c28381e303ce3a4478e81dd03be07cc1688e2f1dce06f40cf82431b6e00f404a89990312032c096507d83be3c741688ee6a0f741cc7a450798ea21c3c3d385391e5200d41ab851f06da41de1f28f3a8e1b1c3441c8602a0eb18e408a82948f6f1edc426879ea0e7078c0418e90a0e3047408b8180a0df14bc019846906e141b628c850920d70fcc1bc50698c72045424050678e9e1cbe413872e9083193c32a86e08ef319343bc885f1081419633a84b0a0c7020c04a506189ca13da82fc54d050e01640da505d823e416e08c8180a0b3020c82bc1f303b9411e06e80db030140fe82387548d6b16c420346b38d661b1435a5037832e098481b4007800e000c81f50558bae0872829c4eb080d1d6e4cc81808e271c4c3ad50518eb21ece3ff87b2a09f07cc107504d909a1eda825c35f06f11eae38487aaa0931eac823c84d102940f61af903ca08b1eb43dc5043821606023c1c7130f051f5638687d4a083001c00088178a7e0e02385c70b102d17ee2b084ff0bf51dce38687728f5b1c2c3d6503f8af20eca3abc84f0ead40f629c8378a077037c07e5039909a1d52516c0e101f91c8e41787229347043c0898026933b044408680269333041c08280268c3f01740da461989ce0ee42034345865a0d12156c25901be08ca14fc61f0a12186214ec29f05560a74154899c853f0ab4516829f13450ab615082ad133140de06f85e1046540d681b9035049a08ec77b5037849240da81ad035206f094c1208eeaa06b3b8c1228f22a067015402c8180a05700fc8155031807a03f2817c44508ae37c2816c35708be0daa815c3ef06f1) (ReplayFast.packedGroup 6 0x28345009169143d46c687b8f7ca35f462c1b7519782660c0c8cb518d826204d48c651ad8bbe3e1a8d5c181051a08028d4c5390c35469e36386cf0d61469631886e08bcb179437051a38b3e07ba8d0c561233f1c2c3a5519d82660bd40a5516f861e45ba8cdc0a30181466609991978cda0b3a821c4e9208546563749193868a464634b918f901e1e4a8c6c4b3143d462e3a987a8a313267414b51878d0212d28c2c1090529460e01e8096a3030d148ac80c0845b19ec09c822d05d945fe3f58736a2fb1d0442d472382961c8c060481387520ee44098a1ea2f705a40bb8126a2f315348ba5177870e14728bac0512149427684e814aa2e7169c2e651718a9a42928b7c6e90689285e25b84cd143e285c09a866b0932052422a8694a2db1bfc405515f9446457c38186f50655126e335849aa2d707246b4516987721ad28b3c37b073d45961dc916382821a0425946b7870a10122e3c38508121b5424145c18b8e1adc2e05161830a45728afc80b144545763778344a2b7176c30d51598e4a1e6289fc0ef024d448e0569154a237021404e48338f3620ca88ac18f09e9444609a866b0842126287ec349065543de2628a16a1db153488650e382960314391c7230e7943563ea87a4a19f19ac24c50cd90561a5a85ec1770259202e0c690608e4f0134027818082c7058c40545c38182170c3938832a16b169420450b18a5e451284dc5a50b9942561c28482902719ac409508f8022422e00e80fca1030d8c8455079832e444282cc03d0129415e1b291148bf7148c2fd502d8326448a7dfc33921f921961ab90b490c70a9c84a4861832644fa42fcd8b1f7d217626f911a90ab00ac85e48538dce433a427c529211d21362989078826f137c09b4845805e43b241fc67320ad0de61b1837890730ccc87b482f89ca4352416c32d2199209e1ab90e2902f0d5c858481389be426a400c359102d1ffe01b908087970d8c1e547f3832a41621a3c32d068d07be19981ee876f0d6c1db437d86b20df21c1c359070509fe198827e83e30ccc0f841ed866607b21d9c35b07650d0e196834286830cb41a0433f865a0cfa1b6c35706d91e76019902c86d30d5c1b4437186ae0dc2216c35d08590dfe1ac837e87030d641c0442986ba10a2215c35d0855125e26f84968937137c24d47298f3a1ca23cdc79d0f351df63ce877c8e4f1e7439341639002058a06cc80101b11cfe400873e8f7f20043df47c190021f023c7c8010fe51c964008724801f1e3c00747538f1e1d4a38ec78f0e391dde3c787768ffb1ffc3fe47cb8ffe1f2a3ebc7ff0fad2046417882c8edb20bc3b64763905e1d8a3aec82f0eb9201642288048e23211438847dd908a1f72407c85510a51fb642a87ec8f0f21543c3475f90aa1d7a403c85f100d1c7e42f871e8fd7217c3f5478590be1e12406c82710711fee41387fa8fcf209c3f34781904e1e023fcc83f0ff11f1e41f87c68f7720fc3dd47e3909e1f8a3e2c84f0f891d0e42687428e0f213438347cf909a1f3a361c8610d85202e43286c29013218c361480790ba1b0a2a2c8130a8920164078544900720442a245039012140a3a3c8070a051d1640285028e87200c2814735901a140a395c80b0a05058e3a281628e531d1c0b1471f8e86058a081c7350205036639580d88e231ca406c407d8e3e01f2007c711001d1c1e383800ea2af010482542cf865e0b3a24cc4df093111be270846e88e31384238447389c211ca1fdc4e307f50ec61ad83b0876b0d6c1da43af86b60eba217c35d085d40be22f902ea28706548a15135866e44d2832c4e720c913de27284f6a20b0cd4882510f8da2443a886c193221941ae1af906aa1cf13a48735119832a4462883c337220d444e1b29112a1f30b0c87c50ad8aae42b21e6c363079942de2f590b6a1330d8c84c506f86ae41ba851c36321451d561ac8754a0db00fc8364201867608020ecc19503b107760ca81dc83b706540ed502b86c640aa256c4e709590f4e1b183d2855b065c156440589d61012201c4eb08051026275840885270ce4149429786720a5a14cc339053110e61b2843885db0cdc17642e7866e0b9a172c33705c906d60c981b48363064c0d841b7832606da0efc19503bd08be0cb822e8467065c119444186ca110221dc365087506be0c981ae890b13a4242448389d2120a240c4e909010a4619c8290852b0ce414a4237832e08da118c197046108d60cb823487270d841c943cf86c60f3a1e8c36307a110fe1b2843e88fb13a423e447f89d211fa1aac33506a945562d28618896b139c25a44b189ce12c2257c4e7095d12ce27384b289e3139427844ef89ca13ba27ac4e509e93ee61b08fb89c970b04725510b86ca442a879c19521e541a627490689e53065c7945075867241d282fc19320bd454e020903c8367155c0d951519b0a363c738845f1ca1453e06990daa29b14d42ba914b8a22185a891c10b2246049a3efc8010fbd1dee422877aa2931a0450f514782420e9a8a2c60110770dbc3d3883aa243034486d4d899b1244828a1c1f5010e07728a0c731107544fe02a80b3214944f60c6812ca277014402e83a29f7301742ab8392816702cc057802686df0d5c1b74e4b867218bc08482949b17362c223846108ba37526c5cd8b08aa11446eb4d8b9bde11a47dc443d86ca10f26c2cd851c9a)) (q (ReplayFast.packedGroup 6 0x4afe00d8094a57b0fe464a52bb89d2139c94f52b985a20c828f3c1bb23cd4ac635882650d55468e05391a2a55b4ab49588b70a55b4a949568cb8a56f122c95ac7e30f4116362c692b38db61b2c2e652ad888a32a22c6c58d255a139427484eb155a2a4c2058c94a56311a42298cd7255f4a8c65452ad89ca13a4576458d992a4aa41ea84e509d213ac5568aed081e248c03b8b35159625e425e8cc507e6334c62083a10b1a3ee45cd92ab808a2192954c4e509d2139c57252a7a31e1a52952c4e909ce4a82951c5df22154a86070843aa53f0d9485b529d84aa067a94dc07704294a66340814105d5464e374866b23254a5e37c86648ccf1bcc33350c581a2175c12380f5218a087a4fcc9f90abd4a5616681dea527012c0d452918a9a49ea947c51503bd1f5e3eb8774a51b1be432e928b8daa1732944c63f09114a1e28790a4a50b161c1e8528383e64292940c00b00d549fe1228da6a4fb14fc0238380a4f70a040da52798cee1ab293bc541239d49d629f8560a4e7042c23f52718d9e1b1c937c6130d5949b61c98053074d474e13091d2a4d700f407e801f013949a624e9112a4cf14c42eb819f043a1dbc3a44baba2822eaa8cdc18523351cee0a5864d10861cea932c0d70bb210ba931c279056949863cd884aa43b0fc490e525f843e1ddc39a525d8f360d1a92dc6ed068d496628385150c29495e24a842e8e271c4c3d44a3d860628f292ac7a90e6603d2929c3d501392e7600a801f012d2df636e86cd16fa2e72928c53f249f16ec2af524d80d2310e880855e97572eac0f18c42a49714fc2af5045a08a0eca924c5df22054886910819ea48f09340cf5245805e0dbc8598068a4871ecc3955241805e48fe3d4923d8e3a01aa91dc71b212d48e606f8236a46f2034300512188d2448291ac641098d48ce01881c523d148c628a8616a35f46bc0cf5229805a09143ad519fa33e157a5bed22916f948be2be83b2a45b0054825522b8022412a90dc523048e486a8d0c52723421d6a90dc5d7243548a619c833b21f5489e2b9865ca44b006c04b5223807a446a910c7510f4e0db290fc53f06f9487624e909894930bd41878a48a43718fc2308600a40314e48354b9d86760cd49004b7da2822df40f18b9ca433177c30a5217806203d290ac0eb0bd608da909c03f2095450619b833b2411431e2eb80d1218e0a9c07a91410c0148462f08230a41f414c1c9520d927a24ec17b8944a41718fc263520981060762833c03101ea419c0cf52078bb2035c21652058c0220343a752038bae1802900c5cd041947fe2ef9112a3fb01440d751fb865e19b440351f9886a12122f2c5e90bc947de33686969b6b36d412a8f40a3eb1bfc88a51f38d8e120a8f8c18f09ed47be0b784b4a2ef414c20483c522ed47b60858126a3d700b40e28531049a47a603587178e2e067a8f3c045005e01ac859836aa36f050434084b0a2b3063437a91b6905f45641a34191832220ba8f2c627020209fa8ccc31703a246628f1c77b0f112046299836e8e7b204439e507d8106065483e51e1898212f456f4a9d953a2c042ca8a9aa3bf477c7a886432051477e31f86451ea9477607480e50301476e8c2810904ba04a28e2c0b50b4a4712484c1dd0b5224228eccaff1256103c55f51d78b6202dc20451d58f0e1e4a8e9c5e10c35436609a84bd21b1289e1678a270295474601b8094a39f01140d551cd8b0a077a8d9c157059d46363358696822b0454241515f8216120a511c1d121a2288c1675149878204fc25950f7877243da2e1c5910b85058e080862702c543de36286c9096643360b89052945345f40a54a278e7e1e32511c7870ed1287e0859094942f05c42594a018e161d124fcc70b0f4127ce1c284088e4f00e4393802692870e1420148538732049a279cf931b8e11a47ae44c7898e13cc5118813831e13c2279c85309e6204c51349098b0e414a409d16d144513ce2798a01128646cc4fc8185145245bc3c9875f0dd20c3c25b915f0b1e464c334866d0cd627cc50f814105d6073c0f444f3928646cc4fc818514520c3c8668a22898f204c26384f31445131e40984c71212285c50091cd1445285e2698a22902728a404d8909142e288c4098a27141b1bfc2774813942e250c8d989f9030a45bc3cc873f0f1e131c2078a0d21ee0c3c0c288130296467409a918d229227ca50bca23128646cc4fc818522de1e4c40787990e7e1e3c374830f098e285c50091cd882245b451351cb8c3e0e928e4c1090251471e0a082e890a746c451144c79446214c37a84c7236b033483051b18dea202a4eac5070a2a186a429c9431452214c5008a2922be0c5c2ca8f8090a7214c4a1915f062e46c2429c94310a606148da4853896e250c2638a23099a287c3358317219a27e4101820913aa214c51350cda2de1ba43cc87930f1e1cfc4078a1690a7164437390cd10a547161c48408a387078c74f51c18ce6077a8dfc6f30d6146f61c2839ca377359c0de8cf8a30307847c044c7a2be131c5149181144e1bcc04d8a2309a61ac435986d10ce217348dcc5350c3546062638a291212250c0c191b313f20c2c377918102b2466c51184b709e546de26984f4898f250c26391b593f246ce85d8a22a3370d140a5909d8e7e1e62263c909030645bc3cc873f0e4a0c3c8cd80c1213a275405284c70982) (ReplayFast.packedGroup 6 0x4742398c57d0fe62eca32fcbb303c6318a212ccd7170210945c585590cbe08e489f914e8cbf335c5c0920b1706109436586d70ab24a545d9914518521cc439592f918be197c32084c704ba078460b52f98d961b5c29c866523a5451666b8b8124162e0c0e38527006a067c3a887a7006a109427384eb25ae0f541e69144a52b335c5c0920b1706071c2938425171601440c985590e621cac01c80df0106009c1af8c29006a067c3a887a725ae4b248a2cc4d07ae3142398ccd717024aec5c8920b170600c40e38527033e1d443988b9501a6112407a50c988aa180266bc425171601440bd86d7042e335c14a81b4a1831dbc3a1821f0aee4a5266bc4251716443466b8031048609dc272855905722e541ce90c918be480462d845b1425335e2ac9304937f156429e85410a7e430458a8425137e1cac66b8b81228a04845c14cd78a7a150429f90c1162a10944df920b19ae2e0a905c425260d26fe2a0853f21822c544df853d171644fe121824b17024be45c150c1937e14fc2a0913f1702090c29e85410a7e482c5c590c1003a26fc11c855920621caa905c06109d213ac2ac8fb90749451611d89bea27f01840bd816d227e45128a7cee70e5545162ac92f7137d2e0627484eb1701335e4df82390a7e1564395823b1dce2f724dfc53f0a8226fc5ca4bed8392067a4dfc53f0a824bf48a78c5f137e451466b49bf8a7e15048a78c5f0c7e1b5c2ac86cb0cba4bf45f6920b0e5604844df81c91629482e29f8541229e317c9058bed0a7a03bc0bd816d024e0ae41cb92faa60f2e2c97cc05124f5451631f84f909fe45128a7c53f0a82453c9518b90a29f453c97e93070a8214fc58a84f90a7a156401681c9033e1d4438d92f907494c1e5f6853f0a8213fc29e8559072e2e2c886805124f609dc5ee80d7043a1dd43989217260b0484395514f99ae4bf45f684f90ab2453a981c7a3260320942cb514fa29e451c39552fd8a7e15049808c5f25464bf45c8844519ad4c0629f85410ab2111c230930317214bf629f854125462e4422192fc97db14fc2a08b9526022e449828443088a111c5f68cd72402317a982c5410a7e2e0c2ac81c7172a191436b86cb0cca26fa980c55926024c0e952872aa28b00d48a24b8197ba3ee45c0530182f605b40778128972313a42758b911f72314a97fc1c7033d4bf69008beca5f744345c552f9a182010c0354b1589d213ac5908fb91629482e2f7853f0a821b2c36b85590cba482c5ca52f78e564bbe06f8bfd847240c25c1c4e909d62ff47dc8b82a453072491452eda0721c52972c1bd03922c528d7c035235d4af604181dca3d347a411d824917ad47a65fb824117a532a638e87b496eb01148f4472b8e562dd23a3c28104611cae9778ca90756149c5b092e5257a2dec976835b0e8e20943a2870b07b616ec2ae85970e561a245aa8cc516d932a69728ca8a5eb139c275808507a54b962bc857b16ba4b245a24ca9a5ca0eac36d86cb09ca139c6548b5524022db49788b5d092a17345b092f38b762be2978c4e709d60fbc1e64ca999524bbe5ae92c903c62d12654c527257a0d7401a83df06da1e7c3a185d916921e843858b610b76157c0f18b45038e06f40e48b4d168232a4589472b8e8e1cac41287a70b2e17cc1b452ed89d2139c2ea85d716ca4a7c5a452eb902a1572974c447159d4b9e64084951959497e06b85d924bd4b969518b64a5c7130456952e18baa180296fc3f90b194b760908bfca5b7150402281c303514b6632291d8a5af14941b652d58d5a135a961c4e509ce4b0a969c34904c60caa968c34904294b3e27284e909d62ab295ec4e909d6150429f8b411f722d62957c65d0c7e2b72956c45915b948f691e86410c7e300a91eccc10c8a3042845c00b0859335e27484eb0a8214fc669cb891f7230a2654c051050207cc0d74c95a54a30d25cac4e909d62e547dc8c5698f712545694c5f89d213ac5d28fb918cd310606f823497db13a427585410a7e2e5c7dc8c5a9797139427384bd15312dc62f080df04c208d259ad03717e1202642188088e6b0fc41e6458d8096150c1c0442787be15e43e987d50f761e941da8003104d109602990c08757334c39a8c410a5613a42738c95211632e41d5842519520d9485b92a3254a10ec5f68cd716e2033c12390da884b334c39a8c410a562f2c63d83df0b1a109c212923d166a317c3cf836898bf334c39a8c410a562f2c63d83df0af20d6c82683b307f2317c02990c10a7a1d0a91eccd30e6a31042958bcb18f60f7c2bc835b09d213ac01788170f3e41341d983f918be3ee45cd80450e0d0eae8458bcb18f6139427583ab1545422e39a92ad18811cd639a8cc589ca139c1f984d49973139c2728ad28e6b32e4654873519ae334c5e58c7b0da61b2c2738cc50d56113424a868915b132e69528b71179631ec27484e70876442c00e85110a12430462f92bd0e6a335c66986d30d9613ac8358cc50d56119c3448aa88e6b4abc65c85390b1a05ec274816d09d611b462f8fb917360e5c59a8127025a010413387352116430239ac267008a2f2c63d8cd30af20d6c288853d0c360b0481b8bed0a5a00b40dd85d9247a1cd2386c70d0f494b360f580bb04152f2e66992c903c62f2a965c4e515bd4b2627384eb258f023c2c383d2a58b178411a52c38d52135a960c68509ad))) (q (q (ReplayFast.packedGroup 6 0x471e11391c685270a541498111214908ae36886d504564dec14c5361898a4d829bdc16f05d94de60c9819705254dde2c092bca2231384888866b0d871fb436153758a8e15d22d4c5ad0b51192e37285f30c9537d66fa84451bb94dce00c802301394dc61b2836108f94dbe08482c121fd088e1119184a6db1b2436a860905770aec330536b9346120a9b4c43109a94d9e2ef861aa6ab120c9aa847ca6cb021c0ee5363896a05bc24253618d2a45f68be8148a6bf17e4263535d863e49ba9adc10108e14d6636486d50cb94d5e18c823704e14d56087843ea6a705bc14c5351896612b409d91028e2f444c87340658e2e01929a7c53f23414406023910124954d3616e8180a697039c0c05349828204e421f5347806a067a9a2c8430c8d4a4e01680351a1147962a192928ef31de48f2415181ce4cda0a7c135145246320a6c14d02a2053a937c6d10d9249ba9a1c05903694d061f9809ca67f020404a533d87ea026299dc05d21494cc602c9330935f16442c989aea6730114991503f8a824b6c81f855ea66f0b4c11a52bf80224afa99ac61f073d4cce1ef8816a6630a1c0da532f81020272996c79f0f560e0a995c0df046544068808068a65319048115327803e0252992d1dd08814c8e01780692166205a990c3f121452026404864ca63f020c04c531d85064c6e0718232a5db4bb40345319806e02624e7c9ad0b2a273a92fc1eb257927e62eb80d1043d26964fc836c9263269418b8930a217034482a50c7803607721aec35d24bd093e12790c6a0af442c82b53098c624c22927c521249d499e1229266a467092c91951db8572476a986c45d26192fb62938bec975f00c45d75207889e481a333c3370ccd49462909250a22312f4888485d897a2172989c53326254c5e18591609797130c5e55277838649da8fcc63123f145be0c2916ea62b063485350f9815a42d25cdc6f721f11dce3b98b9aa62700d41b653118a4a205a987c03f07de446a986c52f06dd4c2e24e83d0a613146c28c89a3004e0e342415307a08e03f297fc3bd0162101297ec525006a4bfa08ac63902294bee2a385490dc14a0e2f0825b0c35498e0dc823b24c5167e2a6928287f715fc1e9405780ae0602053c0a70b3e0fea97cc251048236a293fd27f04860954787527fa4fe37b297bd109206606d2973c5e504694aa627580ad03011f4e3fc87d2a52b1384577527d85e20bd44a045a98b52147292bc4cd077243dc27a816502d212cc916c6d120a5482e2f08614a33b020c0ef4c6b8de21972631c44908c2117c6318c4898bf06148ce4ab7887614249164aaf89ca13a4565484598be4a8c55b842324024bc436d86cb09d213ac2ac85cd108a32446528c77199216ec1fc846d155d211636d86cb0ab2173427284eb24164b9c6358c6f108a3222635c4e908da110c24a8acd0b7631aa905d20b0db61b2c2ac85cd09ca139c65692f31911482e27484e708da110c5644ab798be480497892a30846139c275855918e632d46508495256632f464685bb07f22ada903c0d324ad453e1e68c72a28b11b4903511f8da605d488b82eca16f096c1194cd781a2090c86d4cd3857a04a263dc5790b2d318e9518c3498bf108c1bd85590739313627284eb15452ebe125819e9743090c1288bd6971f0d2489f4b8981062c560f981d88ee71dcc5c6842309ca13ac2ac8ba125662e3c422c5bb07f22af23b9c55908460dec978839c884b0d2416543ad875a4a8c212845f08a63282281c40b136910961d692a3084a30d42248c38875b00c4293842508460d644df84e909ce13ac4228b891892095422a8c3506ca42dc21d910b17b6033c00f801d0a22173c28a83d3185a0eb458f910d04ee429410e87730a0607cc2be8bae908b149c21280ef08460d644df84e909ce13ac234911f174a0d9485b843b22162fd4067801f003a14442e7851504860f4c6428845043a09dc0da43ad8a4e0d640238bed0e921eac3838743075a49f2422c7730a0615e466d4425884a14248858539198a2112212d06b084921164228ccf08aa3292422c467089e32c2212c42525462114667846119692116233845b19811096212873188b6113c6504425994a112465a44238ab2335c3958423254a2e42211c55919ae109458a802d0a4e26fc1ae842318be17544228b8b0e621d0c3a48bed24524bdc5c047318aee4bd43988c4c908b13a42758fb90846317c2ea835d0a4e26fc5d088450e86205466948458aee15e497a8b8c88470d7466b84230ab2139427484e709d62114500853925e241ac9598c631f722e3463d8b9698c7139c6319145189a314424a85bb15a9211666b8423084a2c540e48527137e13a427588450f421c2c6698fb918c6493c6284cd3884a2c540e48527137e2e849278b8e940313a42758cd28847156439584e909d64a945c8914f1f72108c9058c288847156439592a5172213ac2748527229e3ee494a835d084a2c540e489bf06ce4bc48a28c63189a125462885792552493c2118a00a52b317c226845118b63314614514f8ab21cac9528b91229e317c2238b94a29f156439592a51722453c5c4920b888a2e528a7c53920d62e5c2218b94a28b30a49008c5aa27f0a041654cd7884a305e0778bb382da05ec093442597662e2c212850f0fe6197a5d9c07709d613a47dc8b8316fe078c5d04b838106) (ReplayFast.packedGroup 6 0x1b8227ac6fb09e950ce0c98200a863061c1a247c18f820d12092c109024950be2ef8438829f060c18b814ea85b1b44a15c6c50b9950a62b4856f013d509e2b68567013d509642283aa81ef0634079c6fb20c1001607b800501e5508e16493a58586186a527ca4f2749508657c8b01098225faa0fc9c7139a130449a53c58cee4f1253cc6eb14f1471e34091c6a61b00bc9864bed805a2fb2a0ec6fb2369088e3198222a677155c99d51f9821e47e28d5c33b2355506e2d885a5041938be7a381bd1c5d50660e381b91cd938ae79e81bd1c55505e2cb908706d13d362cb87c5104538de0de8e369c6338c40de8f4ca82b078c75e541387e2446aa08ce5f037a3feaa07c11b03010aee03b82ba8b67151c2d9540d870a04526fbc85f1b16117c2228df69c7f3e3c0de8e3ea80b0144a0147f989921fe43d144bf897e2b4a910c533006a4882a00cf9d037a39129dfcfcf037a394241dc52f006611a441d86048a07272428189aa99fb33f40e481bb1ce54eee2a881b0906720cc9de53b99c7e06ec69f53b583c63a52738cd851ce14dce9b981c5037234029b9cd33037638d29b4cd71037a33ea9aece63037635a29a0d3411cee06ec6bd5341839206f4680515da7764572419c83327714cd64d0899b054a272a958c46306e148be03d922ea023112422d90109be3118422c84471be135de2308ce499fb33f40de8d769c6707140dd8e369b1306ec6c442bb85761b7436886db0daa031c06690df1c660d7c99a934124024fbc8fa92b11a6222429a0c03f0dba1b4436d86c90d560fcc99781810d921b4435583f3270e1694085939f07494cd601f835f0b4e1b44364819328064fbc00d93410d5538ce36886d50dba1b6c86f83a6863f034c22990da85771b4436482bb063e184e35692010d610c7e15d835f0d9246d4309831f266a182c307825f04ca4dd471953358576184c36886c920d61aaa8bec52720510aee36486130da24d743099335063e0c7430982bb0d9246d411c86d10daa1aac1d385470aea198412b826322fa0e7c9b480910126134410686c90da21aac05d80ab019a50049b980250a3610fc46b93d719d24f8c6c453738dba1b4436d86d5004e4efc8775369a7824e1c9b9839f041a1b4436a85b121de4e7c9b485ec85771b4436482bb26bb1ab499ac60f26ea0e9a15dd3350576182c307825f04ca4dd49da940c8577154436486d5074e0aec2ba4e33a81a34c444894049a6338cc69881c7037233fa698d35d1a6138ce0e28e32a81b1b540c9855121de0a4c0d84e33839206ec719540ba1420f5c1f28d60a813149c29685331f99501e1eb8e5aa80b43bc10654038aa242929aec1bd19e549be0de91a08c27184c28386dd0da21b6c364935d0d56031c066820d0b624c8493783730a6e00fc9c3932f030246d41d284d5273e11dc25a526f8d921b4430986ab26ba08342d880cd018e49bc18e839f28024e7c8f68263214d500636e86db0036007402d9387030213440a14d6f9c6a078c7044d4d83c63422674cd4d19ca33a42288cee9a9b353423484531add35366a984551a994f960dd93e4a7ff175c30153fd87ca4e629fdcd17037a33c29fcc5d50c054fde9fb8d43037a33d29fbc1bb039239023dbc7b707654f8e0dd93e2a7eb099c09353f39a5e06ec71753ef8c264fba9f8c6d10d921ab493793ef8c1644c29e3c2f5278d4fb61638660a7cf4f9c0e293eca7cf38ac0dd8d2ca3774f9c8dd53ed837233e29f5c263024d4fa60e481bb1c314f9e0e481bb1cc14f960228064a7c701149f0c52d00cb00b403253df9d6a07847b053dd933204b29edc44508ba35ba9ecc1e11f214f5e9eb8fc51fa2111c7de53d7a7ae111422e9016a7af408c228900ca7ab011c0228e56a75317ac9d453d38a5a067a037c02d00dd4f460f18e18a2bb45744a853cf83c634129e6c1e31d0d394e02380451ca54f2e309853aa7931b4436486ad24de4f22958c6d10d924ac29e4c60b0b51457617f8a3ea13b052484e915ca78f04cc8cd53c5863a0baa9e1d1dd08754f0600b802101394efe8ee85eca67314cc99c53bd8dde0d1a9ddc30b05e6252a9dcc6ef0b7d4ede37785bf10664572237c62308dd4ed61b0835f074545f61b0835f073d293e52782f7061e252a527ca4f05ea260a488d17d0d2d23e6488831511f14ece02581aaa24b449428e42fd85f60bf44a9534b8dda4d2a9d8c2511bd94ebe79e863f1e814eb679d93ab9ffe19047fd4ee39b62090c77153a981d610fa9c4c22127120ba2478c8f106120c3c47448f191e20c1c4855225802248929b1c6d10daa4d8a9a5c6e514f94cde36e86db0daa0a640c093370dba1b6c071934aa74f1bb41a153a592a228fc1818a7ca747090478753a19dde09147c1539f8a9e0e4a9cec5e104654e6e056840494f31bb453c40a98152017a9b8c05927154dae9b8936a85e30bc41838309129927ae31189eaa73314ac991537f830a0c1c9bf9397a13a051a9c5c6dd0da21b6c364938aa72b020403f8180a72700fc04a539181ce0b4c117538f8b0207729c6c08b03014e2e88481b6905b26644168026a71305bc14a53878022006c04e5385853e408a9c1c6d10d921ab2936d26d07391f063e08798a7030e4c1cf537f830a0c1c1a1482d81f20492111c2b90445192e0c2830f105a4984325537d82620bb29bdc1670901)) (q (ReplayFast.packedGroup 6 0xb3c3a1821b0a8a1df413f407d89c21eac271837f209a425c28f8cd906ae1b0435f815b02be05840f1858b00fa1d0c38380d91005003e05d84e10f56138c1bf851f005e336438e83570d821afc0ad815f23d601ac0dd88050b161d0c2eb8711001e01e482c873d96ae2d2c5a390ad167d001623482550009086e2eb8245043507be28386c109c6137c0b086b919aa518466685bf07620ebc414800900f613f43b38bcd03de1fcc5cf81bb0351132e28f84cb005e205c66c90cb19a9132e59c8035219513263d287fb09922ce459883e508c61e72264c4c908ba118c65944c98a3e00bc66c87a50ff61b0426f815b02aa1ae45a18bc519aa331ca3084c909961a340a3873d0b7d2f163d287fb0f3e41341f290970f3a32fc5b58c750176021482c4b438f421f143d287fb0a3e138c5a183e50f3a32fc20980bb0b6a079c12a8c1f244207149688c049687147c0178cd909be33546638c0f28c2095426480bb0b6a488434681c518464b446054a9b88d22a6a05ec0bd08312a6e27184df09c22a848de8ac8817b02f41f28a9b0f9e2d0c2288428968702f41f2904d212e142428f8b43177e0da45e287a4977f11742318bbe978b1fec3f384e109161e745dfccb3193e49a4638479d89be1e725a1c0bd07ca413484b909928c22efc0f18b4317062eda5dfc1e317062efa5a1d3130f4a1fec28381e31706137c5a18469243a16442648bc4817b018428f86c102aa058435c803519b2335460794610b7e20c439280bca1ab138c270804300a60dfc6304cd587c6335266cc45119b1426605d909908c6114486a83e5181d435605d851f09c600d466a947d06d933561eb8cd4a13302ec28f8cbf07c60f941eb803519aa33661b790d5085133562838ccd998e31fc90e8caa8853137c27085d5085132fe271841528b60da2064c03721320ffc04284a50302032404b4caf8baa137c2708429088e30da641c0510b3d1f4e26f84e10baa113464187d30851320e26f8689089a1322623cbd9215a2e1a5d1c085004d2de604180268857137c27084510baa10ac413479d8d121322215d0d5085110663ce841928f6311a20cc41916f22e8c6578cbf09c21124245842b18cb1f3c3f04ba38f3a2e8c2838cd907ce0f6c666921d19052e8e3ce83d524251ec63f387b096771d4c5d74b0f80fe0214829479d8f3a311c8e28b3b1746335458787c30f56413490f8c6519b2425c64183ef039226a627184e1134e0e144d4509789c6137c2bc83ae961f2e8c5878cd4979f01a438e87cc97471e74623853708322de48e28b3b0056138c5e787b50f621ebc38e87e70f8e494c20985b5225a0e545d18c650376425a5e7d1c516761e7462384e309c22f3a929c4e10c7a123c65f51c58f3a311c8e292530f861eac3ce8c47243e0e5c632521f89c6138490f52538f3a311c58791c587363352587c4e328f11e7620c8b790f3a32fa54dc79f262521860e38bae8f3b138422f92b70f3910ae26f84e101a610aa3fbd04d0fed106666c8861188e106466a8a9b19062c3c27184df09c215e41d787b90f5a51d25e7c39524a5106666c85bb1536320c58784e309be33642bc83af0f721f1420c80bb03c6445c5e74a9b90c2311c0209413161e2184623804106be137c6668cd928fe412c284850d0a6e33542dd8cbf15362a2c8898443195d2a6e66684e3197e15b45468a831536110c8e283c7195e52060708026a8ff33344308c4700820d7c27184e128fe0f041df83b90ada23445518aad134632fc2218caf086244961af8373224951fe2b68ccd10c2311c27184df09c22b9455a8ad3077a010465f8443195e03849849112a8eb0e6c1ca8b3b24a73194023837e961f494c5878c82a4a70f6c66c4b0f810a2184623804124a5218627184e10a66218459d8b0f18ca011c1bf87ab0f3e51ec40b4c0f89c651fa587d47b197e218459d9475174601741b0819309c6137c989879f209a1f3c01e8b0f004e01e404283b119052c3e26f84e1019e0384657844508552186a3d8039161e138c26e84e126261e7c3d287ab0fce048408b811d181e32fc247848b0c8a111422b8cd5195e33341b280e107323194a38875506fa06045d1853d10c151fe989947da8b61052a3dc3e519b151862719460a8f3104c2dd8cd8a8eb01140dd9475017651dc1ea809aa8ef14cc91fc02f247e0db2a3ac533037601149f2932304720f5493554738bb20872a38c4a1087e10eca37c63122bd01c603890fe876b15e41da546d881e2822a35c6070c1a16a2942c3390c5e1b82819c08f250915b60c684f08acf15b42b3851c836f40cc0db546984aa09146d25467903615728e6c63509050b6616c91cca8cb1794118535f8be64d7aa31c5e70bc61b82a30d31328b6104aa2fc54d0369517620e945b8f8e1e8aa2cc5dd0bb61b82a2bc2650cb24372a2ac183062e052a601c67705d91a4633584bb0d21281e2b985cc940b2bc417b8a4a940713a427384eb140a281c2108a029803300c6008180a8a7068c41c54518c5618a428e40c3830e030aa27c2c11f7d5136316944b870a4254a24c1770811511e2b99296905f196432d86ac818720bc0615445870a0e92a21c56b288531ae33a86710d9e31ac30693550716027aa21c571013d510637886aaa87f0e148eb543d8c0e31aaa1dc62d090550e6187919aa86f1bec27754358aa6) (ReplayFast.packedGroup 6 0x1b541fe848481931e7c3e78469085232aa03ec5490c621472031ca870be62a12014cab90be62aea007c419001e01f42dd85230ab2000c01484c90192018c06c853f243e1ecc40e855d0c7e41ac61b40d9984e312c1bc803b074903262dd84e307ce104c3e187c90f561fec90f879d08b23152031c5231966032462c40298832003c03e85bb09c6138403180d90052036c1f387d3193e18fc22c84130f12122206cc4e1186e30cc31f84470eee1222014c063001e16ec001841909c6132406c8c9f18e20fb48ab8b6708aa10a43e887c5083602ec01f802881b3003c2dd84c90006106406c8461088e2d8c63683ed22ad036620c863f001e16ec291800309c603643f087e50fce1f8c3e787c7103620dc21484130aba0f5427f91570c0209545b140db9966328c223877c80c7106400785bb0436138c03184130f921f9c06d4063801e16ec10d84c9083201f41f383b7185630ec24e921d0a2a444c0318b52876f0f541db421b801e01f40018c3704360f9c8358cb28437003c03e8c3704360e5c596421b8832003c291854480fb16ec1f29460801f1064291800f07aa086c03e8c44843732ec0078419043611641f98cc68437003c1ea841909c603643f087e5209a1f1c20a80bb007e0fbc63f821b20c62f323dcc03b20951e263e387e48efb32cc65180d90eef3194214473d8c7e2a9a39dcb2d08c22c42388cb6b08c232ca383c45908ce2d9a2c5c7c70f5d003e00783b78006484a007cc450832148c007803519b1003e291800f18fe0f5c03ec07d1975003e291800f075232ac2ac8cc7199a127428a911315362dca10dc4e309be01ec2be83b682c3138c26f84e115ca0e1455a40798dea46d2031c52308c200c412a80d90fc21fa43f187ab0ea620dc90f8861033e486c6138bf9037a311a002d0970fee1e72001c003083200140b0851f00f216ec26480630392086c5f69229047209549878bdf1dce2d6a10dc0790b76132401f851f09c61d443a587cb0e16106c2b280bb0c7e086a2a2c1c90b76138c20987cd0f8a1f2c3a98823103a2fb42b2855f0bea13f42cb44c989c60f6c84b8413091f1f143dc40638b76138c1ea83f307de104c3e187cd0f921f2c82687530ff6207484b8c7503922fb4031879c82c3001420c800300f216ec2718161091e0f541f983ef08261f0c3e4904d0fce425c06c845918e9123e0018419000a058424784c923e2026a264c419000600140b0848f0c7e14dc26484e309c22ab494a85a50a171be42e644c98832000c0028161091e18fc03c85370a0e138c26483970a162afc2d290b50b9a05dc8f9450b8df2132e316865c8993138c1d2838521462a0c1ed8b22891f001420c863f000601e42dd85370a0a138c27083730762123c57694451579123e01f83a5091e4d64a0e80f30df605a432e8097244a18b4042920e891f138c2708ac3288a2bca1d8c0cb013507be042908c82c301e42dd803f165a032c0b081ef07b6086e0148c7083df138c20987c3072e1eac90f8c5482c3138c1ea83ef082631c43e1904d212d01e6284851f197618fc06d87e10fd21f9c3d587531036487c630816116e601e401681c92452057c2b08bef181615041568281173d058612a8bed00f1036e31f84e1091d03662709288819314fc90f863f0f564baa03cc39716710016001853719a2138c01f800507aa0fbc63c90970f721f1420a80bb03c6418c5e44005800600fc29b8cd109c6137c04e8079010a31e42bc83db01b20eda001c5070832138c001800501b60f5462283db185648746198caf0fa21f1406485930835057e0e3924681b7001400184190a0e138c62280db0f86105405d80c907e230ac84b87bd0eee079c60981e3175a467488b82cd05a22d4c5ec946913f1036e283904d0f9e425c615921d195e30ca002c003188a30ec1f384e3000a30ac1fa909701b31ee43e28415019302ec04d4005810a000c002907f163900160018419187631141f38507005a03240f18bad21e61fcc1688b8717b206ec12293d30ea21ff400240c9988a079c60940bd8fc6122a04cc3e7188900a60428098800b1e7422c8c368007106428f8005000600a4007c3e308c601f400783688053147c66383e500fa32ca007c7a10f8a32ec27183e50b76104a001c0050832143428585070a3e1374001845119b210a4014802f00661f443ea87ad0f4a487c1b483d507ca0f5c5b98c61161a2ce463f90d5010a4c8401380db0191000e20c8005096e141c00183e507ae3332001c51f09c601f4001800f20dd01f6270845d0c7e0da495a84888007147c271800306d2003e3d087c5001d000e2718003001f104c2dd8cba80071424283851f09c6137c3e187c5209a1e841b6800307622efc00740638bee1592002c4190a0e02f4265879f099241340028b3907ca425c01a842b164648745944005896e1e843e2879f209a40e428f84e3005e33640f783e5082a104c05d879f209a425c28f802f19b2141c00280632442078c12a80d9001f2d6c90e8b62800b1ea40f384b70f4a1f9c399851f0d7e056c0aa86b909c2003c23482552466164441d800509161cea007c4e10f3e1eac271837f0176413484b802f0f521c7400791eb00d606ec03e85d703c61cf406cd059010a020c5db407d8f1213843d584e306fe079c3b783570a3e1b0435f86bd02b6057c03e81e30b16)))) (q (q (q (ReplayFast.packedGroup 6 0x13841b0838507120e1c46c8679096a04fc09d89f8886311dc270886b086211dc2708a3a886311dc014800309c20d94218847709c221aa264c4770052000c27084c90e0e21ac1af84e108632b2c21888d710751c1e2708477001e132420c870711aa0e5451dc3b71595235627083a510d70e14565470789c613841cb839b23ae317465384290fa21eb41be87550a7a45d45cc44c98e0e1064001802908ee16b4264835f001e21ac46a839508064e6c20286d50e2205dc05880b5212a11dc2d2835f0052000c27088d90b522bb421b802708220dd454948d5996e11845b7486b8b5a0d7c270804101c2412c43587cb070a0e2446c80270cf24522435c0e10082138426880fd0e76440c57885e30be64a5416386630cc20e5436484028e770e1450f86d508051c46270886b12460e14218883a8e0f1064001802908ee16b483587c88b5b0ee482580410e0e1c4424e85ad08c2115464f45ad96ce111c5b144c986be11dc014800309c2144428983870b5a20ec2018409077202b4549904b124600ec20883a50ad22bb223bcb1108ee13241ca84e30006003c01484e1155a234446988d515362a8c20c84df0cf22c74218851d0aee1cec62a8b2d18e2011c1bf87af0f760ebc1ed8cba8e77138c0018029083211dc46a8aa309921164591873b14762cc2591c4e30006003c01484e1155a2344469847715362a8c20c84590cf22c74218851d0aee13241ca84df164631d462c8711008e0dfc02087af20961eec1ea83ae9647000c83584769477138c8ab84d114762b02264c4e30006003c014847715362a8c20c8cb718f211642308cc316de455c2688cd1158216442644b1d896a05bc23f8395196e111c6534a9b89c62a6c5514b078276009a54dc47711aa138c46988d109c22ab4014800f000610645838cb7074a111c1c6838b1536329a583c00308ee138c46988d109c22ab40148419160e10c4588851d15360efc9154b1189c2138c89c8aac960f11dc1ca84e309c249cc5564a9b886610c424e851d0792009c02087070e2111de271802908322a8c23b8a17942e117422c8447187612746194a17986e11442318c9f093a32ca23bc4e3083223545518a1708ee2b042f985f9157e28244f2c2c7025511de50b84e3000600a446a83a7073e152c2708aad11a623444f284310a3a11d423b84dd0faa2a0c093816b03122a6a50bc4e311a623541cf83a70a96234400184e1155a00a44f284310a3a11d423b8433083219e426e8a17002604fc2598a3b15821f544b180fd15062e6c52f8a9915f2098c895830b160d2be627184dd025a43fc0b58a9b922a20fc2088abc95331bc49f64a3b896e03bc2718aa309c22ab40ad81550be617e455f8a090ae62af416389632152297c187909c942f13842718aad0052279421988d111a623541cf838d13f300f401349e589c61064001802911aa0e9c1cf854b09c22ab41c68aa311a2234c33c87d3096a05bc09f813b0902009c3168abf0bee03ec50448d58832000c007802913ca138c46988d109c22ab426e8aa310520e6446a89f908fe11f43e9816f02ce05e4087807d096a0f243934829905232da4fcc07509c62a8c2708aad021627e246ac4e311a6234433a8679158215ac46a49f98832000c007802913ca0e7427084e3155a234c468848328761b1c36786d500fa27e424e807720c616224fcc4e308322afc2f986ab15811f561df87d493cb138c2708aad072e0e6c01d8cb71546412c22c8cc309a22b04085943b11ab17cc55f483b8b52100c20483c502ee473428e480382de05dc91684b482c347bc240411382e20ffc25a402989c6137c270811300522b9455a8161076f11fc23e81770daa1022014c4df09c200a41db84e109be46c40148aeb142e1062014d1b10226106440189e510760e14014483b81e618b49bd4803a362044c20c8803090211f40b380f310750d0e8c8834290770e1441d480389c6137c36386d520c205a440190531541200e08986c720c2059c23f836109de18d431686312362000c20c84df1076136446a88028227137c270811313f228ec8d88aea9477044c27084df13f2106440586fb15d2285e2f98ac893f3044c20c89e5070a27e407b883a93f346c408949e5831a03cc83086c70d921bd424194491077138c26f8029154120a622e8c3e8227137c56984df09c62ad40b091d713ca138457281151476000c20c8113153220a457c841112524e6c05684090daa15fc24183d126e2004c82589c703462e4c22e8b869053058427184df156a138457285a5216a51340bb8afb212a17cc57e84d5224d044e26f84e3156a05848eb89e509c22b9408a8a3b11ba0d9497f880502ee268c089840906ea4e2c1cf8039138e208e0d18d84900b473484a86d50c62100c401c3bb0a391f4e3e98c3308d22d8a3e9c4510fa51ff620184050daa1fde0bb84848fd3100c20286d102e212d23f2c4e115da13849cd87cb124613442088a928fab13441fa47d388aa2d4a3e5c403080a1b4450b47c9895a12bc36890cc8f7b05048c347b389be2b4a3c4c4e11595086e27184e104351df648b841115991dde54a8a970be62a22014c4e309be00a233ed363080519e633c867d0a3915162d290528837163c663441581320ff661d83e5198d02661f18098876f03dc574421b953e2ac42f98ab281b7249c2f9892481b3) (ReplayFast.packedGroup 6 0x5043de843d0bed1b0651490e8886312dc10c863d0006026414f800f09c22bc426f8ae50bde1af430a85dd0bbe10c454983b922d212d43de89e312f205c4525915506062bb4874885710a2088c3bd87671472218c4e1443181320f5426d409989be13840078ae50006137433a84310d82134404c877d20a6100c0be80ad022651643dccb9d22051df627084df15ca1344549806312f2000c218867511b2236c2d493c90bbe286c25a80f1027640c43bb409989c2003c26f8ae5000610c436084d1152625e404c85390a6a4f2c50d80f124d61dda04cc4df09c2003c5728003043218f421886c1094a134454989790cea1df43bb915323a60ba4525809914360bec60983e51845026626f84e115ca0f1433a88d911b6000c30593c9013214723bec4df09c2003c57283c5000610c436084d1152625e433a88d911b603c450d860b27921474815809989be138457284dd0992026497d85530b9a102457680ad0822248a3bbc00316e60f949008b528d83137c2708ae50cea1ac2218c4df09c22b9433a80030d5210c41dc8a930d821052218d3510bbe1f2210cc00f000617bc35e84df09ba056c0aa86b909c2202c57288db11b24a544bc8431143603c410c82ef26c22bc433a946b0c0e1834354877d26a246b41e28b050eed1df633a946b0c0e1834354906526a205cc1e287779d221b82242c15b0d720a6c9bf42199016138400789790862286c0789295000612145a782191dce392a10cc4df09c22b9451c903717aa086452586af828217de34082e88b5b0b242d64485862a0c1c5788a730c0e1834a1185ac8863202c270800f12f24a54001860f058e2bc42628431090a0c3c53985ad83160d52242c00f10164a5427089790006183c57884c50862236c30488d90c2216a416384df15ca17bc35e86b90d2a307c42d84db0f360ee48298169015a0d54491943114e510c627080030c1e2bc42f786bd02b61ae4177869510b2214442d873f0f0a1e6c8b78a730632292ca2a91991246080c4f1439190b61e6c1a2400f886205a40bb800f0722418424243fd8b4a51641fe8614890b137c57d862d21290e46007843102ee05a400185ef0d7e137c0aa86b90c7a0e4446f88dd070a16b484a8805076e176c24291ff0c2a186c2ac812917360a6c3938a76890b0e743dc83a487fb14d42e64391886205a4830400f886205a48308431001e17dc24286af0952100c24e83c50c6a18b431c817d09ba000ca2c83fd072216b629c853507390ff600185ef0d7e055435c85ad002e143447183fd1166412c30d8b9b073a23242ac82a50e4f0d1c388d2610c9116b61b180030b5a20ea383c00319660f8c61b86c18a7240aa357c00f086212141db84a98d9e11d4089448582fa05dc26e86e1070a121425484028bef003c1dc89428b5b14e420a43fd8a1a146c30a409989ba026426486e109460ff2264cb0907ca2c3223bc5350c2910de2ef90e68863003c4f94419a8b2177c2ed817909010e461b185df093a147427788ce858b311465d844508ae32ac24e8cc684370f942dd8c3e80c7000c29c8029886231fc1eb8c44801f1b5450f4003858a202c162856d00520b1400186f50dfe42ec00786c109c60554266806314b22aa4552895d14fe163c10d406380520b1426680030dea1bfc37d841909c6018c21b859309c6106416286fb0dea000c37f84372176003c1c88a63158e26e43608155055e20ca1c8c4e308320b1437d86f5000600a426680630dfe10dc85d800f072110de56285f3158510c61ed83e518550e4636084e302aa17cc2c78a6112ce086e18793b68007000c06dc6c90d8e512a064c5110a260e4441d4003858a00a420c84e309c2000c06486c90df61bfc37a8ab115ee2bcc92b8a950822163c492818f080e13c424e8cab25d232ea064c80b0589000e16280290006106427184e1043603242f980db09de41842678169156610c482940db883203242f9821b058a00a400184e309c21bfc37a8ab324ae2a5c06d8407086316b450b40c989c6138454f8029058a495c10d90bb001e106435e815b02aa1ae42708a651512202c37f86f5159a2b44208858f122e02b40c78407081213c424e84b719a232ec4b5839507320c3c6228b3912220324986421b8c7a0b14014841909c21b2427791b5099a133c3bb821b0b4a1df406dc63d0be6036c2088af4858b00a4007800308321af40ad84e108ee13242188829142e1ad438383650e4e0e141c388d913c619e43e590530d9216942d48aed086e0b1457785f30bee2bc450d82bb0e22104454984d122ca1abc52582ef14450b161c284e10d921b5450b86b513c619844e1933b058a36140d18a39057e506a162c4e113c6270c5fe8a1b26da0b141318a3914e6471c0d1882f140a2e123e9c2c904251f2e27084770e4e0e1446c83870e0e0d942188003083213740be84010f963e1c2f187d3143617dc2fc929521862bc23e9c7cb08ee02c42708727070a236438383650712038407d80268f9705dc0b484310e4e106400784c910a620a2393c70706ca11dc20c8029099210c450b86b5001e20a400184dd09c20e7c3e58403080a128436a86dd0b4a05a40bb80b1212a1f9446c89e315e216a42f985f9086e4a5450d872726da270c876882314711c1e20c8029099210c450b84770fd2106401484c90862285c23b87d30006)) (q (ReplayFast.packedGroup 6 0x138c0078aa309c22ab41b2862d0192137c55a88d311a205f41c58679071a258c00185ef0d7a056c0aa86b921ce10cc1e380ef07920e9c020813f01fa183c163826104d22b0485480d8879303bc551896311a623442f78039024204fc07e86650c1e098413486fd01b22b021e3c4e109c6003c55684df156a0d9431690e7086623440be838b0192234c28e8aa30cf20e344b180030bde1af435c83c707fa0e5c03a8027079212cc25b84070c1e0b1c56086650dfa297c8b7830f254d101e271800f11a21384556817d07160324469851d1546258c26f8ab50006282430e80f10faa1ddc54143fd89c2138c0078aad0216258c4f28127025628240c580f1090a297a1e3c13f00ea43921b2c17d09c2138c0078aad071a032446988d109be2ad4001836502ca05bc09f83c70c3601d407d91ec878f177c2ed848086cb0d9401f8037074d0d96271800f0192137c55a88d311a21384556817d071619e41c68003078e0d941d343c7a0960f1c258837909690f1e2ef84330c2a009c268914886cb032400784e309be2ad446988d109c22ab40be838b0cf20e3400184dd072e01dc48a83650bbe10cc23a86150c36147401387d507922a0c25984110d461aa455e84c927e21b821b2c07702fa1384271800f155a032426f8ab511a623441c58679000612c425a90e70bb6185428e84d10792025a09fc13f160d086e01b8ba282fb003c27184e1155a000c0be85db22bd05f600784e30192234c46884e1155a137c55a800302fa042c8af847f28761b1c30a861b007e1b3c219904b09a24524358802704ca01c404a417d801e138c06484e1155a000c2f786bf02aa1ae41ce81150ab228c4085943b136a2afc30a861b054e19245cd884b24ba297a089c62d22bd0326064800f09c6137c55a80030a72044c20a8a83078214d429c907f074d044e0648507001e4c82064c0030a72003c27184df156a17bc35e815b02aa1ae40318a8307ea12dc268896315820c5c5148694801f003c06d80c881b34d841748a4e81930364064800f0d921b14001821b02fa43dc1dc86a320a6044c30a816902ee46b432b812882fb086c270817d11b2236c06c80c9001e1b240018a9306ca2bb42088923015a45da1b2c6f90de6185210dc17d09c2003c00185390d7205540ad86bd01b2086c54984150d462bc40318acb0b2a0b1210dc5ef21ee12dc351897915e21df45768701287229ca0bec0d924ae003c38186f50df6032400185ef0d7a055435c84e1083205f410d8a55152e15b425b861512b214e429a8345861e0d8c1ce82af1351086e20c80d924ae003c38186f50dfe1bec064800309c2185429c853500c60d145688af504360b121a2c003082a12742f786bd02b6055435c84e1068a0b142c783e512f629d46198c37061e11249b04345882a12742708acd074e01dc1e3417d8832036492b800f0dea1bfc37d86c9000613845798af7152a10442c78925031e101c278849d02fa2b3a10cc58f058a018a06cc00f07fa1c0c1b280d90192137c270821905360d121fec00f09be13841fe4365801e137c270836507fb036c572436581b2138400786ff09be1064573870314e20ff400183650a6a33442ad89c08833036c00743fd800617bc35f81550d7216ec3934365801e1bd406c863d0192185400143458d8e042c0c687170251036600780db09be138457286fb15d1032600780c90e061bd437d83450006178436385ef0d7a137c0aa86b909c203645758a7115d215b425b836506c60a6c1529185146d0d9626f84e1061e25da1b1c695231e4e9a064c34509be003c36386c90006177c2708ae5070a03221a2c0030bbe003c36486c50d8e138408983b9068a12c40b7836306ca12043838acb12f2130c6518449088a2dac8a98c3a86cb0d8c00786c50d92000c2ef811307720d142588171081213841c28a9286c7003c36280030bbe0d14258816509e10d1600780030d461b1436485df02260ee41a284da8227100c0899052868b036400780030d4612dc2ef86c902b61ae427086ff0e06495c1b18403081202b41b2834514ea50e44bd4345800617bc35e81550d7213841e3895914aa0c3c1a2918f21d10f1e00184e10822163c0be891686cb249c57a8411152d0d8e92b800f00061a8c37f86fb053e13b438180d90bbe146c28c85110d9a1b2436284dd09c2044c82984a5078e0604111899901f601d40958265213e4d0c1d38365083216ec1fe836315a11066270817d268226ea1fec00309c216ec2c7836315110d9653a897b15ea271418793f686c7177c8a9839516de32dc2248ca682fb0b1465d8cab22a611245b940d9801e000c2ef86c721cd03263fb8408801f000c1fe800f0bbe03241c287fc8193000c00785df07fa032408580d88193137420c400f87fa000c00785390a6a46f2007c3fd083605f4405800f09ba235c064417d86ca0d8c1b0867c819316a4064883b0cf214741e2905302fa12a4370441b9016003c3d943fd9016003c3c443b7870a0eda10cca71055e270204cc2a50c95003e40582190c7a003c00184e1013210c44bc84e115e213742628b0b07fa138457884df15ca1af40ad815515da1b0420d8a928d832bc42f7916514960c0c3604431801e138404c8af109be2b9400185ef0d7a056c0aa84310a6a426c57684db0efb12dc1dc89790d820bbc1818a4b0bef) (ReplayFast.packedGroup 6 0x44ba414cfaf1ffe11a46f348238822102c47a48059bfe09146d447fd851a4d323fbc6c50bd91fb637886648a77184429d47e98d6a0d123f2c50724611f6e07590688faf092c22f86c08d37043c34d47d58bbe10fa3e5c087011216223e4c6d50d9219923dec6070c1a14723dbd329203d13ce27987b38f6636f422e8dce8f67117c2308f628f131bdc93c47879e4e111c796477d9bbe11646ec47778eee37f422e8e048eef117c23490228ed707740ec858505d1014e0ca805306c200dc5bc472787ca1c9a3b4c3930a1e0f4a393c3db1f511c5e6ed84611f9d087e3eb821e8e13103452f4435a41609aa1c5c3610716043c24084350a391c1e292854113491b0629991ae8d7f16949cf46bd815a151235cc10b0d3718b4240467d8a9a16b2325c7090aea3d1a2edc2a713cd16fe41585be8b5b04249a141258316049229ec0450a790d161a28fb88a7b06fc03544a38b06128c1e84519811e161c0ee44f1a8c610fa277c49d087d13b6122825304aa368a26ec4dd0486094477b44dd9b9e09046d744d98c5e513a267c4870c99132618a85f50d350bf637e85ac85e3483417882fd128d12a61f99156894b13a48d244858bca08da23dd035098d10de0fc90a4886311ec1c9415380725202062c1f3250e1fca05fc0bf02a60312217c16b02f2049a20dc6e9026a13048cd42cf8cee434a0f6c1a303d909fe0d881af0a1e431a0f6c3010cda07440f6815902ba0b3c8f1827e88330764043938c83db0c040e8866d03da1dac3b4877b0f0e46cc13f4415893e10e20e6c55b0399101e06b947287fb035c93343cf8b22464a1e6d4691dfe090c6ef43c98b26165457143c78a1e141c2ba43659ed23dec1fc8f7286c7144c286857486b70654a194345a0d2187a162c33706720964117421980724c1a0bec17d1bfa3f14229900c82fb37d422f84491f79056e3078a9881e7324407982191666056c664835b03ce30841628c7702fa30f41ef84e909d60fd41a28199037607145cb8c071f72099462d83f913f90d6e0218045284a167c5cb434582fa30f41628c77199214cc10c8b3324824cca162d2c902b50866664803702fa078c5e392c90106032c99e417d992203cc27484eb1992079c0f18c21178e020c83f8b3302fa316c7dc8b9703762ecc01f84e909d609a488b80fd017600741ca806f07260eac38e853d103e493a0bec0f31992079c61081e3178e020c83f8b3325e231dc9518ca507f2011c60b8b6d04d2445c50180bb033201bc38a87ab06fe11b465a416188922a7a079c0f302b7056c5e3415587ae1edc98940f3999e086412a80f302c24b2463b835b02aa14c404182c502fa2fac1b1876f2182087c1a282cd162a2e5a1b1c255006214c43a4819f06ca0d8c3f98b9686cb14c412a80310e92067c39680f30a1e0d8c5cb81f322ea2ccc42a8cb486c706f40dd83ab07362cca0bec08304aa00c49648c7706b6055429882d103be07642bb81f3172e0d143a18749033e06ec0be4345937e150c1d5839518b50b16667821904aa00c407992c918ee30f42348cc907be209c3d48733242d0866667816116da055429886d30d963324355808320fe4b4c5998c07005a09340e292a527a6329465a874f088e190c91b417da0fe2cca0b0cc2103ce33220adc1e3199103ce06980d101e505562eb85d501e72fac95d8ca481b3034c22a85d5085d03261f78063807e025a014c4bd21b245fc09b400f8fda1f6a001c0c9000600a403180d9099a003a06cc2c50a7213c427781650df648640be400f8192018c1628003005214e485d800f0d7a138c0aa86b909c2036452d895f07fa0d9206cc003005214e406480632096004c00783c920c2036436386c50a2a177c1e7816080c703248d88029000614e410c84df09c6003c06484e115561364269818d20c203cc36384370c2900a606490bb001e000c2f786bd09c6137c0ad81550d7213840318aab14ba086425b8029157606340798ab915422584187936106c603bc14d810b223900a6064800f09c6137c2698a81079a00a210cc56d0191018e064818d0432000c1e3853501920b1485d800f0bde1af427181550d7213c407984b7099a018c5288a87068a2a12031c507001e4c840314219878e0324162800f09c625a41e484f109ee13344b2895d043225521e4c18d01910f1e06482c52176003c00186bd09c6055435c84e1078e0f2452d895f07fb2acc54f85ef098a0c3c07b829f1562088c1b182a5145d0f2600185db086d0f1e064800306cb063406c42c58dea133c277417d89621b1427740d9a0c213c407986a30c290326007800309c6137c2708ab5155a2344469817d071a03641cc810b06ca12042ed862d2372032409f80fb21c90326271800f000603242708aad02fa0e2c06c839512c6042c1b284810bb618b430a91b91736297c46888d300fa2a8c26f8ab50cf212d42589119077e0b149e286a915060f9452182f518250d9627084e3001e2ab400180c902fa0e2c06c83950732042c46988d109be2ad426e85df08ea14741b291b90c2a1f545418af904ce049c0b5912a86cb1384271800f155a000c064817d071603641ca89630732042c26f8ab511a6234433c84dd02b61ae42b98659157a43fc85490a7122a297c0b5841110822a0c2bf87d507ea2b0425b943881b31384271800f155a0d943168003086e))) (q (q (ReplayFast.packedGroup 6 0x21e4449485b802e216a440c41b10f200940ca8ea3234622f4753841b10da008400b85911186025442dd4130d7919a68d188c6883721e44368a0511a6220c33488b1083621d2334c867032e065417386c5140a21b433484b7222a1a5e44b887c8cd3065c0ca82e5004a220c43686e902620b9c33488790326466c34b886f0346229234bc6e90d2e216c43e879b01ee0d041528880912f130446e488384f6065446988af10f2064c454827b004a068c445487990da09ec186831710f121b613d88cd10da0c2c441486d916621b40128195112e22d40d188b911a623140e888bf913e032c68348b58326065445448b3804a09ec96648a38006306244dc7bb245d223e08482988547065c0c9834105360a8c44845bf8c46201a27ac4c5117d09ee2df84f510ce00940c9819504f6228c2c888931136068c44748a384f616fc0128193032a225c46281a303a2382c0f38e1a84f716fc27a80250326065413d88970346228c45448a583c6382a451c0250b7e219c10484f504f6225c0d181950326032c17e88a306c64d04450c1e527d109ee0cb819505ce19a45028277004a16740c986e70b2209ec450888f83c2386a13dc0250666065c0c98c231c863bd40d1827b111e21bc40384c110a246322dfc02509ea16740c988a5140a234c4588875110e22e426083170dce164472181bd0b7d229627a8867105622e44528591112700940c981951c863a9c06581d11a8a06ec44444f590ce0824012889311ce22cc0d188b511a6230c0e88301113e06e406584f491a7065c0c9819505ce0b9436793529167064c0ca887f062e22a670581e31c85229e0b383548b7f16fc8c6482b832e064c41548a591720c0445648a3832606540f08cf09143009444d8317034621d244fc193032a06ec705489d804a065418081d11a0d226e18b886e89eb143428984f51a4a0afc2ba487383164412151c2a3225e22ca34cd4191c5d13d60c989771a610be627a82f9062221da27ac8a905fe21ca012c02509ea22422fcd00103c63b2a012c0250bf21a62442cc03064121c637985cc8d334f0434c88678042005c04a469989ea219c43888e1004a1a6427a859111c91a66101889b0d32221244dca05064d226671a81bd1ea122160c98e430376032c6a2487190ce134401280ab06b60aec50286d10d92080c19086b090cf009410184f50d32219c349c8dd0d2621f2433c87111c213d437788dd10ce21f2438c4f511911a4e25e88d689eb009427a869290cf04d48cd469985de1a64381887905fe22ea381c2f3061621da061c0a501851a4e40580250e061a4a34cc197032a0b9417381710da20d6a349c5f9042919b685d82148bf3008400b8207012913d6055835b09bb1b244054303816e16c41ad400f801e04da012c025041a45b44504025832e064c012882b113500960c5830309ba009444e889f0bf222645cd88a710e219b40998693232e221443384f50e7e21640f18a550d3122162fc88991736229c44f82c90326082444288a30b2201dc9b94693804a227444f85f9113221c40998b9b114e19b40c5830309ba1e343c2873f10a213d4433820911461b9c2c8869289eb515425b84f51141227e44f8885114a065415388d311460d8c2ad8e9503c63d42469c021002e26a244fc2c3113d0c0e012889d11a622645cd88a7060621c2469c025113a0bec43844dd89ba229c5cd889f913217e60cc888489bb17e426e46178dce234a2fcc0f71141137645285f3113d00960cb8195004a0c64172816505ce1b141618354804b065c0ca851b0a1a2264012913505ca0b9c45381650d8a0d542fc86170c3a065c26e4617914e17e44388899062a146c286819302420bf430b888514b739140dd8d468bf322642fa82c91149009618d88a7113221c428d80250a1a005c44f861d01fa03c42fc8349032e36bc0c98d8f225e226c13c8dba940b05045024a55898a227a528c5ab0401293e16482c3053d030e37680c291a31b3c363831911a20ba2525c53327c9290e019852f049d28ee2c292bc947307cc1064a37810a460a518c4fd260528be89989bc91bf150429381bd0ac1217e6c5885f1bee237a514c097230600dc8f64a23803219ec33f8566942f12f42628afc940f06140c1890e940b065c0ca868105d9280e5018309060e25d2501ca19061e24fa4fec2c9041927e683d8f4893e7362467449e78f9e481a4f2c2c90429278e37c9226938b4f3c699497b8c4e25ea4e0c533217126ee0c582bd0dee0c6c1aa4157884211c40ab90ce93730c2c8cd46c38c461b0c09b49a9841202524bdc42126b525de1a493f692d31b141aa435fa05e37642248fba8047110c6ea4019804600641af809492cf0c3c20d47878f0e11742228f44885b05bc0944361891a11b406b85d918ca10b21afc35f06c2257a4b2c79127792586224845f1eb5257e03b839e8d2b19ac374869492b305d437049558a664d1a4a1c2690655249e13c84070ee21d5c471491784a609446ff4915837639b2488c52b266523d636786c50cc1238e2a193b291bf37fc229900e91b71b3c35644ed89da137246cc2890369235618d82fc91a716448fb48d182ca0d52467d34119fa1a3c9fb486b87be3f9a431c6f9140d21564298f9703c63a8a429c1e103ce3b72425c5e7087120ee16091c8906700540098142905f516c20b482b857a) (ReplayFast.packedGroup 6 0x186c28a83d311c2112c4d484e509d22b740cc8a2e94ab112c52e84e50cb20eaca1286db1379239e2258cb88db70684972444b94ba281425b86d30d96295435886db089e110c22588e7072a0e6c0bd816d09ce13ac5b48c5704d2298400f812d0cb232348dc83f90a2a0f4c63948e794ba112c36d8443254612fc27284e707564acc65e83ef191a2384979476997c22f941fc8bdc88971b6c225844318711cc628a92f507e91b6e52e92a30db630d422b8ca08db729749518a050e621b2c5b28ca10db6139436b84eb19121da41cd807702420eac438866525b22ffa3b4ca5d2546281452a87310da61b2c25b86b116ca09a402080fd1912007400f8cad02f61394274816d09ce13ac595812d14c6314c5c8876911ce0e541d585bb03862722531d2a31912139c275837b07f20e94637865907a614548dc473194ba4a8c3984a61873605ec0b6804101fa099c0964a5d940a12dc36986cb0d55281652e8a052595297627284e7142e297425d898294bb139c2728a1712f9295652a84bd09ca139c2758ab494ab13942758962940b13944b784e509ce4b8a4d4c4e51425268e0f18cda92b713944ad8a128b8702942cd85c2933b00c4937499987f22a8a4bbc073004d256e0cc89bc92b32f9c2368bdc91cf12fc25b86db0d9617341ca83f491cb32c41228be691c331cc24a8ca091bb095465848d791a22dec1228b4891a309541218bf490b317542eb8c3525762f6a25fc4e509ce12fc4b7895b097225f225fc4e509ce2f2c25f8a8c90af0b0431784d90cca15348ba90a5211e04aa0abc8590f1e215c3ee8156914f0adc4689389052a1b1445348d38116048ca07470d881e2b6a308c6110c12067223fd1d309b240da23ec52f08c60fa4344870d104d043e23e810f08fd23361f8809a919725042608a1c919309546d0488d802e2232463c0171121231617c8126918714d430e405780b6015a460c5710ad606720a7c4c1029d22fe0d091090a9a509245ec0b5004d22ee15c91c891731aa42ef9349220d22de20788f688fb11f408a86310465222e1f790a30a0e40aa000c001001603d22b2d2430701144e00b888a80bf144c2a6854b00be009a0a1c67902850b8e33c82e30285158e2b284f90ac500ae015806a916b153ca1a47bda0a24792007c00f12f5006600c87bc82a700640a9421b8032086a33cc0190cf101f600c807c827f006409f48b38032510a458c01918d522be00c9426915b0064a2848ab80324622454c0192851159e00c8566914b00649ee489f80324fba44bc01927e120b600c882c8b5300642d44893803241f243ac01921dd1dd600c91308ebf006483c451d8032430a04fc019013d106e00c899c85f300644cc41d18032268a013c019004d067600c851c81b7036c405419b8b4a218a00bc27b05de00940f58021002e227c11c886711260a6c163834904c6099415c820d019602740cd81a310ea22dc45786ed06821e4c3af81e903761dd20cdc021002e027413d8025032e064c0ca819b059a07441938e071afe387467886f322b206748908e0d07e61aac17c841a8337065c0c981950336225c0f18e071afe3874862846708d2385c1f98e0c912f065c0c98d8d1c4639ec862846708d239d41f98e4e9127224c433487584f600940e888ad112e281418c88751162259c457489f8042005c04a889f112701dc449489f84f60d2419581990042005c04e9159115522762958864912f09ec456831d11711dd61ea8025032e064c0ca81e319e2340c66e8d1b034603442eb90550eea1dbc3d3883520de213c68483f31a29224e0c9819526e6078c44981bb038a35ba449c193032a34140dc8cf091134fa49fd4883857621c22f3ce09037a3a522a9c17312b1057e293815e8863154c21844158bce1052092c2bd02492186293886080e3041c03840c9810a0322440c62928790b1606f82c490ff000c5af487d800630ba43dc003164d21e60018c9290ef000c647486f80063262436c00318d121a60018c8690b7000c64d482b8006313a3c6c003191502ce00c81eb004a02ca261c367281512fe26184be8f17118480847859c2606ec68747038a56165a34bc0ad20a50a8e5cd821284f709ec8d882a28cd309046c0461780062ef227ac00317c50be633a869285470a8c010801705f2078c04a8197032a09ec89a889285f3065c0ca827b226a00940e8887706160be45cd88ba8837064c0ca81bb1c2d0a8e0cb819504f644d430b82a311761c0c4338195032e09ec89a84f511110a8e0108017012a065c0ca827b226a082444482a3004a064c0ca8e0b0346106a30bc87d05fe219c44884f5832a22fa20dc1950326382c2868513083606f475282fd0ae9106e415888685472e6c17c427b804a07ac13d820b0c2e12dc20d886d004a0a8c8fa866903a213d443b4669883621e4436827b032a3a9c2c888c310fe232c8cb91d522dd0a8e20d827b004a232446081d10cd221b430b86972782106c43c82a28cd321e443681951d4e164447042a3804a1ba415187910ece1e148d19123117a466443d4617883621e443680250042005c30b887703a20254065889d113e21ba30bc41b10f221b413d8025032a220445d81d102664664751878d0f161e1439f876d10a2515430b88691196216c334488190da00948b787910ece1e148cc888103c6008400b80950836)) (q (ReplayFast.packedGroup 6 0x13a42638a01141d056e14b84e509d2286c22580f309ca1b5c273815b09ad13ae46b8c3909d6256462486cb09ca1b5c39692af07551cb66188601073213ac6148959189a0fe436d8c2c89d7180427284e909d64a8c55e8c350db630b4396839918521cbc2368c3107f22ab2397cabd18711cb655e872d17f60eaca1281c118721b2c36b866515711cb69518abd186a180414b812118722d540698c630062485c397874f10b22af43008c3902422d546318297254630d406992170e5a1f3c1cc85350cb230a48a2928317b5238682492de90b30eaca1281bd0eb51cd69518c528db7112c07984e709d61cd2369c3f9082d180630086d311ae30e2369cc8d165e0a5c1b3839f06f62e540dd922109ce13ac1ea83d7229d180647086010da62cf442c82970c7a19641d586db137e468401a88d7163d21660bd816d27ea2812369c17b02da049c22580f3254a2cac22385ef0da61b2c27284e710b2256a36dc3ab0db65092300c8e10c02281422580f30da605ec36584e502da139c093826304ce4b52502c297098e256c500c29709ca13a44d1c4871435216613192d4908b14242ba4601858e18f414b88450cb215cc01688d712b2268c2988a0510b2180441e8753033e06ec8b38a00940b18f432c8573134614c40168297102242c43d285d70baa20343028a71069228140f38a5494e31a1414b832b140a0c344fa4a0598364aec5eb49a3852e312436081bb158a2e9461289a3069228e45e8495998c625646248b7b088a4a94658495998c611742238c9516a9211631e82970d961b5c1d5865d137e211436d802d2341239601681bb16e9237e2978a9a91bb144430d48d1a5762e9a3b9c23921f90a5e22580f302f605b414b81270472139427384d507aa234446b8ee70ee60a5c54b88df11ca2fd45f38a8517b62e0422391e691af112c66280f291a30a5c3b98a9711a20dec27288df11ca13a45fa8be712b2111c56548d182f605b497781268ee7239411c8be90ee63b9c5b44561805a29d44084297852e1584468812116d12346468856111be0a5c46e88d714e22dec395844707322b0c5ac8b410096150c5028b55006a4cb44084a0587361caa46ec121052d234614b81210ac22da446f8a710e5611b41cc8b588ac32a5c46f88dd0ee615841cc88d108da095463348d191be2a5c46e8449155d15863b988df0d961b5c32e856115711dce46f82551981158636588df0dae19744688561052e08e45028b8f0ee529d6859806a91bf112c07984e70ac21aa427284d68ac30a5c2b08a7511be094498248df954a29d4a1283ab037a149c54b84e509d2306c55d8c1d0062112455e8c1506de1e843858a2f11bd2af6225920101e529d65528535052e158432c88e525062e840908b488ac3239411c856116362c5c1288ee71625158653a856111ca08e455e872b1dce2fa255ec2511839158653a83ab154a50940e189bf052e23942938bb301de2af45638561102a40e493b827703ce2cd2563c1c309ca13a45174a75954a14d414b865911ca2ecc07791d314ea079c5f84aa5954a3094562c1e719b52b0e0289290954b094c552406b805a01140dd806a954b23945eb825525de2d4254bc41f25464a9453848bfa5762fd214bcaa511ca2f4c14b8c1104aa4bbc5a646df803e077a14bcaa511ca2f4c11c817b0dae178436f942503420a5c81b8231152e0b445d481e318191b7e36f817b02da04a236fc535154a23945e985e1032e08e422580f30dbe1b4c0bd86cb02ea1b5c961903716e222fc14b48e58482090c10b8aa5089603cc53a88e5169a1caca2b88d691cb2b0c122844b01e64b0c11c8aa51822085c95288e502422a1422580f3258633043698175007a0d2419082ed010602741ea83f32062312400e844523ce167c5d24ac3889603cc9618aa5158609146084ac3842e112c079803d04721b4c0ba834906420bb488f8083019602741f983a694eb29d455dcaa517ee2aec55ecb51183a112c07992a51836139427394252402305426a844507aa04848f38b1a95772a945fb8c1d0cb2066455cc4e509d22ace51789ca917f22fc8e94aa595660a6c0bd816d0dae2a940d0829715752a96559829b02f605b4a12853502522acc14d8239089603cc36f86d302f61b2c0ba86d7154a4b0c9bc8295052e17848e98b71117f22fc0ce885703aa0baa559cab315712aee55281289573092c1268b7a956708ec11c824d1dce2fd2555c03901f92a9614d844b01e640dc96191e89537091c8904a998ede101a54bca97169a09245a84a97849609445fb4a938a960e4a25fc533049612fa543d29f18a529d653a8c2504822fd2542cb3d048a2c5a541c50f22e92a06236875494eb09141298bd694e3139c27488d7253e23745b24a638a6209149ff4a6189d2139c5f0929f18dd297683f8b2094ab13a42738bf1253e32b225fc36923162552225c44b14ba12fca128a05837a0eaa398c9550a66462c1b444bf8da6281436584b70d621cc425f88e182f605b4096473194ba14d432c873104ca186a25fc4b7097e23841fa89a9810a41fa398c8e1097e12dc39848e182f605b4470812714ba0e6c1d59425037a112e22584e513791c363868aa291c3297450284b70da61b2c02088e10d6209a407e88e7803e41fa470ca5d2546239c27584e7008205ec0b6812d04ce03f400f853914aa) (q (ReplayFast.packedGroup 6 0x1ab246cc55511b12b9e68b86411a352b9637886ac95a3190476c4acd8a560f944178816958f2b1c186830b12e92b1e5378317129d2b1638e802a8013105c3e187ab209a00243a1493192620c2c18689368b17162c20b4abd8496419a55dc46904aa1b0255ccf2304aa36c2557c61f0741295652a8f82954b00d4293924b247620724d2c52513492a6e091811b0ccd2a5e091811b02e92a1e022854124992a1606f802694eb0334063817494e705c40bb80ec940319e45004a71827e12c24acc67909591a3e4ac92148d1b1a3c346900894c314c4018929c8f631ec42444089811a022428e47798c4a1de252ecfff048a3c2252ac2551b85288e12a8f92940b13541194a018b060f4a255c4ab0aa526fe32c82650849262e33c84b292b70cdc511817a92b3458c94f48d785921bf43304805900a09541218f12827b04f4469c139004d234633086290465216608b811d10b11de60d182a70ef122fe19c810902e9215e160862f0de21fb4330856b0ae200641d585ab10ad22d694c93a8816703e407d80b2914f062405581749127088418c88a690b3199c8c143698a660da2420c0b3040120fe0f98518907b016402a81748ffb117c7b047f98a66335a123c24722151da6241943b22b51cd604581748e5f062c31791db05f9093e29882430062480c1278b3b10791cb631686648e5727dc18d89f080af0a744c384c7054a262a000c00100ad1bee00088b48dc3000446946db80025192278c00109e11b5e00087fc8833000420c44858002121210cc00104311b4e00093c28d970004973466780024e5232fc00128c518060009458836f00040db45e580024a122aec001260d1476000907089d7000497b44e980024bea273c00121bd1396000866689ab00042f244cb8002224a229c00123b9112e00091aa8847000441f43b3800244221d6c001217d0eae000851c86ff0004420436b8002420214bc00120e50876000905c8303000482d417f8002411a0bdc0010dc105d6000818082db0004a31932482b722b4330415587f2011c5e7841681e71bec26540c387c61fe41b440338c8642c2000c0330002030c27586010db603cc1cc815516ba2d641eb83f926261e7c3d5904d25be48bc5a08b4500a203120aac6010196445c0aa8cbd03c62f0a0aac6010196445c95280f307321b6c06184eb088a056c6568c6f17820fe42bc807b02a903ce22580f309ca139c26a83d500021cac95284eb07560d9c300829702fe05ec0b68175024248840de81c7284a1e1c600403389d6180414b86db0a6600d401992a5043a0eac39686c1102250940e387a5101a04845ff8c11247a4b8210ec60107321b6c01992a509d600d401b82970d8220443cf876f043a314c1b58b8b032601448768277080e2f7406f80270106197a1b5c601073206e496e421d89d600d4408879f0ede1eac36d8033254a0874637836b171a2a04639436ba54a1b6c6378601006e0a5c0c9805121da09dc2038be101be009c0418bb903c6320210ec4eb006a20443cf904d0f56180401b80c307ae0fe496f922f043a42245bf421d818613ac1eb803510221e7c82687ab07f2002491787cf0db600cc952836b17822f0c236908b04390dae6418600806713ac2998001018618043958b5d07320f5c5ac836907f21e7c3d5904d25be48bc5a08c831689000636d84eb018600041f283d71901000614b84eb00660004069845324aa0daa10ec46d07f20dfa000c3ad0c0200041cc84eb0066030c1b38297084613a429590cb0f3e413436d821d2546314c63783f90af20ecc006873518c6436a10ec6db09d600cc06184e921961e7c1d68423190a32c410e88be89d30eb42ae8cda843b034406183ad0c0200041cc8c6707f20a5c3d5876f209a4b7c0048ba509d208722aed2a31959002628084ff001113a613b90ec8847030c27583e507ae1b6c66d92a318dd0eb606184eb075a108c1eb86db0aba2982211c4230aba2952211c4eb0a5e00cc234836f0f3e4134300800107320eb4211855d0db6030c27484e714c248bc3b483f9150d108e27588df075a13ac297803308d20dbc3d2880d0f3e41343d5860100020e64061829708464b2453085790da6180c27f86cb07f200261d9800907011b4e1d684eb0a5e00cc234836f08461e843e285910c0200041cc80c300c24b2453080370106418c52e80bb0da5157646f84ea875b13ac29783ac884723445e040018db600021d6c297063d000606184eb00660eac36b92d70f421c2c29289bf000232042dd855d075a5094642863f18e50eb61d581bd0e5d00061d5872f000206f42114001818613ac01983ab0dae4b5c3d487330f3e1eac4df829725be0eb41fc800107011b5e27580c307ca1b5a39accc125463282365c4eb0a5e1e9440686cb18a64aec46f8bdc8e5f0a5c27589550ea21e9c01980c32196488436bc3d70db63202061c0c319191b2e2758469052e112c07984e509ce4b049fc40c38d96030c2368c8909d64a8c95292bb193a2f9446f8b608d971b2c1d584230dae1cb62758297037a1b02365c601073231420adc4eb06ce2564222873481874b3c0ad84eb0d96180422580f302f61394274816d09ce2bbc03b89231386030c09492a51596135c2228b9b17fe0abc53940c38c02018427284e905360b0c0618a728daf13ac1b38959088a4a8c64446cb852e) (ReplayFast.packedGroup 6 0xb5c1ea904a8d274c3c68642d783ce078c48891f1072a43e41cd803f0ade15a42da80bb05ae031c10480cd130a1a4c5d688c716492eb64458e0b1d362ecc74e4b258ade2444815891107360e548f881e303ce0b5c0638209019a15a42b7803f130a1a4c2da80bb164a2df45da8bb317612c962e585c9041215bc2b48bbf12220e6c1ca91f103c6079c16b80c7041203342b4856f007e261434985cb0b9216d43678589033a1804592803f013a0fcc849832b05f202a41124b25817602444d581bb1c1e384402380068d2700fc05d8e1317763a7c9f181bb047226ac04883f307de0c848b18ecb0aba1a4c46242d783ce078c4888395073600fc103856f0ad216d405d82d7130a342c6788bb3205634324c2c5cb0b92081c0ca914101064af490485151696261453a80a911a50b5e2e585c9128e34ec592819501064af4904851505ae2d2c53a898583a22eb23e0c10906d5029e4d08935136a272c4c286ed030a1f040534bc18d7a47c42e585c9041215bc2b48bb9177f139c5a588a9064d2ee606680610d9e254c57b858902de01f45598e2727d60b2a432c04310c92eb620d8b7e88630334104801b0042199c19384311152139a488cbad122202ec0f181e717720f9c1f283db1d62383474c8eab01960824a098d09007a4f8c6cb823904aa0cac3548eb69773078c5d689110b6a02ec5dc8e0d01964a4c68481bb008a2ef60348719083b1f1c20e4bb9922216d405d8bb7a8ba4c4a2bec0930af92ece96f83f90b152eb64888083040e482428c80cb0176079c5d683d507ca0f6c6a48e471eae4f8c168809d1df200f41218dd0975b079c29689112282081c904851901961af495e85850b6a02ec5d6839f09ce254c16b813905ba2ecc5c793e31dda08e412190311b792ece05d8e3928ba205a5d6c1e71222450410392090a32032c35e92bd0b0a16d41cf84e712a62eb416b93131a692eb605d945c92a703345d9491181762444065894703c6079c7568e131d3e4f8c0dd804504724e641ea83e91d9649ac86e8d9904aa3b42488c2072412146495e86bd019608242c28515228202ec29681e712a6428401680cd09ce2eb49f181bb04722edc02280690e3a1ea44888f5905ae2eca488c911248a3f9422e91b91fd52ede72980690e2a1c743d590390f522edc7d089111fa52ede2a1838311c611ac13b8b7e975b39241ef8e5892a7079c29682070a321af495e85850aee48248a085b501760e7c5db802d175a4f8c0dd8045047201a49cc87191eb220944a9832a975b45041039209257a161428c86bd03ce2edc71e8bad05ae139c021843114e92ede69d82d7019a139c5d9ca75000210c25d6c52d017621947244ba9805a386c75f8ec5037605525d3cb931a02356c03d8d608afb024417c407b8afa01ea5d2cf4d082d2e8e29584630d12505a03dc07b07f2411496f4ba187f22e7e417931297333a5c0f08f20972f386c0f08e42937f14cc21289bf0472095c13188e51c46363446f8e7a972b10944df825704c635f469088df19d92e4e0658d189723071412693e0971706845be8b8b265d2e3e02281bb27f92e3634f861497170b6c1fa8a418d420c9a4a9c6850b2d25360f18fb4928f078c68747c383c6342a180c2f9004e05fc0944067948225344a3830112a5001e1fc84170f861f34826871d000e019a566c3f915992e1e2b78569032a172c2e4859f0512006c5a581d8970b3e7c7b08dcd11be3bd22edc057098e0abc2ed4b81a7ee079c9a0422b84564cda178ca4105e12dfe2a4863a929b0bcc186894c94830c2c18b82ff14812dee37986ac96f3180426a827296eb0c14188831312a52dce2f4826c96e3310c03748e191c2492a5b7c24b049a37b25b6c66720b12dae589829496d32c4c8c24b6782ee05a40944b6585a208c428a919c836f062c19a907721c206da5b1c47502f52d862c4819c96930cac5a4832687174c241c591f896bf0e54987939a8cf719fc33d88c096bb00f4095464d8dd6193230dc6010c352d6e58a8e0096b3478450b8ad2836f15340db4b5781f620b25aac03d265d2d4e110832696a302142c44b4f849a48825a6c6d50d9219823edc7db20e92d2e19b817b0c6b0a5c31a4b478b1201f257bc6cf168d106657b8418906722b432e44a785b6129c4194b4984ae0bb25a3c58916252d160718a04966b2cd42f24b438cce0272112c091004e0c9c09c8224968300041c94b3f8cbe440a59ec2ed064d2cee1de9052967320f40d74b1f8d9e0b5414c40998c4a0262350c6a1163d2cd636782d505292cce02a81b496630c9c15d8320960f2c1c6dc4b2f85724612596c3b3036923de0c188f6965705ec1d98b1303692ca6144817a821f3ca40874225844a0bb231ac67b03391296252863503392c9e0c5855c96470cec37d90ae8f6f477c3db4b2188a6440a58fc6a702f52c768eb92c696370b5c1934b1788d2119c7e04b1588be118422d8fca962718dc319819c962307ac012833b03a60b5c17c8174961b078c68b4b0b8cf22c2609f84b28b07160c0bd4b0784863ba2582c7771f89195e328865702f52bf60bd82ed09aa18ea57dc4d505592be616b832095ef0b5c0ba4af586760be44534aeb95d62bd47ce86431f1d2bd632086451f252bce8178f8d08ca371a577d30110312bae7918f1f0c7e3c723b5c0830ed52ba613d86f31152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8401f82f914ea10645a183f31ed618549a489bd1ee211347b34139a57a143c9048f6d08320b4496993311e06378472a824327c5024e95e850f0a32020c0ca8d571aaa356469b83db08324cc417c8cf7012606f44d540a9a57a143c2bb92090a32020c0ca80cd018e02ec29681e707a60e8401f82f914ea106409c809d004e0f541f980a903420b5c2208f751f2a0fe41d78ba50982258a16bc02d05ad11067bf8e61266210621e9c1e7257a143c90485190106065406680c701760e8401f844105f229d420c81391a7634e401383db07f2010c2c5880080af4af428792090106065405d83f71a620e8401f84c300ae0f4c7148f311a52145e29684a3805a10c21fbc1b10dae0a4a1e9d2bd0a1e48240418195017614b40f383a1007e130c0d88d3107a6492c40a87ab00ae128c01683f68947146428b84a280af015c41682f90151145e69592df19e5128e0ca8d2d1a76015c20c810710590f4e28c8441008e0f4c25144c3832a0a4c36b88aa87a700b402381b11a624f8414e83d31e69128e0ca8f3d1efe071420c93e108360a72220c519032a350c6af8d6708320f6c5d9841b268633fa218c1c3150d105e0c48b3887ef148488043d984ba2cf21e9c3db02a90dae036836a87971414288861486d701dc1d042d783924402145c08d027e0f4a0e8cb5d114905b60f08d448287130c16b40ad87ca20bc865406d8ae601b2053cd0d07f2342a036c63907320e540a180bb014e110403640a7866a0ce45be8bab166e292c11c829d05963022036c63923e20e641ca8143014e0e140368ba71aa101b68f888c7028618e41cc80a703a2081c0b68519015a0e24036937303762e5c3e089be80db01b405d81430c720e648f880a7070a14cc0e8828b07c6081c0b6851907aa0dac02293e5248a08e4559901b24d61ddc86e898486d747c45598e6e85174d745598ffc83a318e41cc820702da146405380cd070a01b41ea808523e2050c6b48d7317260f8c0f08d791a8a128ca0984e7007a2acc9b98b950516049a053c06d07aa05b40428639073215bc2b483cb2146031c273851712a602740b7801106d501b631c8399072a050c2da80bb014e0fdc0e88ba9082e1f343e2871d0f424c4c72781bb008a01b20e8cd69173e3542053c0bb028618e41ca83990412081c0b68519075247c41bd85b503a22ea45d681e1176e393c0dd80a683a32e1c6b4416d8c720e540a1816d03a22eac63e83d7192d07460b683d5278210c40a1863907320e540b684c30cfe06ec01680bb008a01a4387874b0e3a1ea435e85cb0b9208248f8856f0ad207447da8fab1f8a3ad41ec81e11f923d845dc8b4b148107460a1863907320e54261802d0d7a172c2e4820907aa15bc2b48865102225540e88239002200f4190839302fa11d45a5467f8cfe398a432c95f07ae2b32218c6bd0c7205b42e585c907aa081c1cc856f0ad206549048b4b12a62d54872416d8c720e641ca8143017605b45be8bab164a2cda0b6d1f1118e02ec0a18639072a2e2c35e888d02da10c40498091176202ec2998865019a031c31c8399174105b604980910176050c31c8395019a172c2e480c7040e47c42b78569032a4af490485151696254c09c814105ba009c021838d02da2dfc13b8a99174f393c7e281bb15652a662999313164a4c8c3cf8e231cce066454c488d8176050c31c839507322e2c06686bd0ad22e9c218888d03a2004401e91ed07252ec65e08fc488632eb40f08b97164a3d820e8c0cd0ad24cbc5a085cb0b9215bc2b4932f12a629d45a5843103a12eb675a8b251c352ea67da935d2672398a5d3c0cd0b9617241038639073215bc2b4819524122d2c4a9816f16aa049a5d0c02702fe23125c5c6390732050c6b480bb0b6a0e545c3cbb71aa12c9629992aa959b3b140f08f76930b4f6476b495fa3023b3a31cc63907aa15bc909895e911729846f5467fa80e393a261c4c31aa118e6103895f0c72068487d917116fa016401f80cd018e032c09390ff0572157231cc95f21f2222c2b4856f0196257c01f8985028616d405d86390cfe2ea459281bb15992c9672b8e5b091f0fe420b848f245d2b3605d85b50286032c2b4856f12be00fc4c286390cfe4f540168bbc8cff050c06585690ade257c01f89850c724f5401691f10b96172410480bb1fb24d747318ecf192e3ff403481e1118e1c547c0867f0f56197c5408ff68c732e9c6b442d79ad2356c6a88ba11ac1050e16b81430883081c99d414385ae050c1ea8207270e45c20a1c2d703422df40c9856f0ad22c9410390fb22e2006c00e8059088217242e58a75261e2bdc2a98b4b0285110616b8b25040e45c402c801d0036010c00890fb04ee15a4104917903ce078c87c81a116fa064c2b785b501762e1c2e485cb14ea2b3488d8a0109ce0a241478b130c6618e41df844117162eb47438e7f038a08ec9f04bad83c64c4c9fe879f033207143b78e7d080e3a3a5c5c1e31a9a4f3c6818d11262608ec8948406959b064c05d8af70aa62e2c6838e991d362b3474e4b87840e45c402c801b008600442b4820921f645e40f3852d03c606845be81930ade02ec75689471d3e4c8c0e285c90b9629d474682890aa628045c54b2585ae081c2cf90fb170e01c21d7c417091e0eba33fc56f0ad206742c488a90cfe0c9a488c3db17650b5e488803f0ade) (ReplayFast.packedGroup 6 0x1bc0b69341126235147cd81411c8505b6049806f00da502402d80cb040e001c99d82090b6a02ec02180a9088205b445093f682db24c40a083d3171e3d7a0a0c54116e101be036940900b6050c0658009040e001c99d82090b6a02ec34286f30846426c2e692bd0da20aec35882cb264209dc037934100d22e5c2a08b7100c901be0548441037601bc38a8719207220948e7927709fa0f4c3938596812701b4a04805b019a032c0048207000e4cec10485b501763efc6988141015a24c40aa80a90882024c14e93e482ab01a45cb84a31a8905060a180cd018e032c379909b0b9a168c15d8139226e029e01e855c80b7072c0a0806d00b64b4c1038007018e03340a18155019608240b690e5014d050601f806d040e001c06380cd0286055406586f3213617342d182bb027205042ae9136839701b406583a6814f050c0008b490d7e50aa02dc06d040e001c06380cd0286055499d80cb00b64d0400482090b6a02ec7df80a722da4cd20aac083257a1064484850f0271016e0368143019a032c021805b14ea072c0aa80cb21c1072e036814314ea032c0a090e080b7072c021806d0196001c104816f00b61afc2e686c50de60894143812a844b0f641954093a81227146b793cd01264ed20e5c043019a032c08590a7028205b60858155a5a6049a0a1c6cd0dba17320a0c06d019a031c1038007267608244388883166208ac165404380da033406380cb0012081c003933b041202ec8a08083257a4824484850f08460a5c37f80ad0272106453a82dd02820a6416582390286010c1c684d702aa4f849fb8cfd119e2b1c50b898282ab05540f393f682ab24c45598d3e828704e426581268273016c0858392815b020c0ca81d08153078c0f38e0a814f27146b78f51005a149c21840699dbe07847cd406582da3462023ce8503c63c82004c6c72515001e03682070b6a001c2e680cb019a00240238fe11ab63f6436e80bb005a149c0e484311cae500c008804300b201a45a1871907aa1072023c06d0196002400385cd040e4ddc2d090f90b6a02ec1b580a900ca029c0a180a7008e40147f8802d091e0f549c39403268239dc0348ca925bd029e6b48d7b1ac2149c24783d5270e500c9a088e11a01019605d8b9302863b7a004c06d000e17341039377019a032c36e86d1041216d400487c3282a0194a018011008620f40c985210176078c0f3802d03923aec74d806927fa029c99787191d521a1498783d5104a31ec75c406580da001c2e6820726ee0024a0a80cb0f8616d405d852103c600b42188e0e801301b406580070b9a081c9bb80cd0b421b7487c82090b6a02ec0329403003620f405685210a7e050c05d8441128e2cc40a083fb001102b62da806d040e082487c80070b9a168406580650dba0334a01883d003600449dd93770b461b5405d8b0d07a6078c296802d098602b499780a916620f541f98ec305a605048fa84171db615e41fc815505262e940cc8265119502b605d81e3005a130c75980ad07f22cc4761814107f501969bb80bb00ca148429f83a10152050c05d89470013078c0044065a6ee02ec1e993d100ca02a40f189111d8502a61f790a280cb4ddc9e88b0d07a602ec0f18b8f1d65015e01a8541037a2692003c06d0412081c2da86c70d8a1b3437986f90196001c02b80651ab63f8406680c7017600b429381c90862395c0c9813914ea0e8401f80a91d7e029c0f08f6e815310644988f6e80cb015c79980a91ab63f8479981cb019a031c05d802d0a4e10c472b83a1007e019475f81e11ede029c53a8b39051a2cf2032d2bd2412143c1fb40578176015c11283a100ca050c01f80bb200a3b7c0f08f9b0b160b347f840658286011c8028f511dbe00b40e281e100d23e6c38a87ab00ca13e428f838107f240ac7f84065838a019411c832a844b015c05d8d691a3235ec1d0803f03c2351411289c50b163584166c48f07aa4cbc5a442258a4e071c9258815103e1eac3a9930f0656358411c83f92082067a02bc0bb032a020c28c92bd241215dc28a8057074200fc17c8a75013a0fcc0a183d5200a3fc481283f9075e12549a490128287149c16b4057a4120b3495e85150aee14640418195019a031c05d81431af600fc29f852705f229d420c82dd1a8a2dd4690835d269235b2003c06d01961bfc37c86f30d9a1b1436390f90412081c2da800700ad024e017843080af015c3e183a1007e02ec0f1852d03ce00b475e8e9b0862072470781930126029e05d932f0656089411c804300c9024e0668a7502122ce2003c5b500da081c10490f90d8e1b1436686f30df21bfc06580570176024c1b585130b16029c02381e30a5a0b5c7618ecd07b6001a053c947014e2c322c5c03f07de4cbc1438a74814f14fc29081e300120ea4349400986b23434053857907b60022289c4410987078c29681e705ae3a92220c1e303ce341a20bc1e30a5a3b0c7708edb0af20fe43448ba487a7078c766428782de2d2209cc16f050e105a049c057019a031c05d80928153144c00b889526f20a94443409383c614b4049804705ae3a540e28b9100ca3b8411c829e8127079c29681e3128e341c4e28d17038e492c1d0881f007e1d4c4308cdd02fe03f49878269014e2b9c4db4057819a031c02b80a9257a145428392090106065406680c70176079c04981390392)) (q (ReplayFast.packedGroup 6 0x4ac2b485c90282072c1c9839f008203f20e5c017039505069b9818b0e020d542e48205025a0414854907702562e6c18c8269167e076c0a081c5159905064e28b150281076e26781da962b38cc22381bb1c592c363149118950f2a1c6d984611e5929463088a4914a12c062dd856295ff475c4434af389d2067214bc29727e52b4614b823915e635cc6a78ad124412bce11c8af31f8a393429681e3008a4f8c75792330176020c82c8dd695e70a5c11c853324422b444728e6e95a3164c4e44a3795a23b52309c5b10c250a7614e81c7146d26167fe81e31d91224e4c281e703c63a82309c0b7040109fe041820083b307cc13f820b1126076c30981d895cf080410542098b92172c003886709e211d41044acd8372078c678427f83e609fa0dfc17b0df618ea054c0a9037e1102560c59f03e6431a54cd1d7041d2a1e22e845f1b7529e629a85749497082c10a80c7040129262c0858506fd290e20186b52775181607182368bff4cec1cf4483a686120a27dc60509f617fa3bec77d1f71053e2c886e7029d2906102933a947b3cf40e48d2c946f07146b84a35a1d61f2433285e50c5622b49a181d514a1285e0418a0b83ee4e3a501ce8d03c63cfa4fdc2451e81273e2d48696937f472c69848c38caa193c4614929898224a2461c3ab0c02230a106c335041917062c885c0936f1bf437c8214936b038c11a49af935e273a4d6c4111209234e2d4840283a70b9c17481d311a526ae9de834714f22bfa2edca030bb627d24d3d1d70425083619d820b841a082a1afc2431dd9008e817835f08b6008a4cecaf31eb918e631c86d6922743cc35a42f792260bdc51e8a6e92a73e444a98f8e92b73bbc1218dc292a716ec7bd494b84a64ec2489ca4905ed1c26384890e8817102c2088912908f211c80a84491c05211e22384611be51d762b982148c9b2c04496840f158107360e6855b0eba211c32649498b2229ba4a3c53120512516287910d14a124f66c381bd1bd124ee35f85cc922b082c8b98214841b001c10649119ec611742238f5a8ebf038c3af49098402241e2d8939e91fb40cc35a48f3a8364e7a24bc135092d0e1e1c383bb0339140e04e8b0f0a0512c633c84b08fd31fa499d48e18daa2bda28bc5052295038e0718516919f19dc27444efa616145427744ab8956128a2c1d39d0bc2016e07380e300b608c22bfc57f0b05232e33b861c881b1034208840b11f91036483840d1415231e4d389ad081e23ca45bca2128da2412458c69f0cb922ae2f28b2c914f0c5c18589fa914316142c08656912f4cec1ce46378c6e45d244ac27516a609c2446cfc31bf611a4810465d8d9e1b1432e48458a22211217bc94912ea0bdc4a74887939222dc4da48858b521022441cf931b8e119c7c6485790ae09441208daa90af3bcc1218dca836f45e40db43398df2256a182c33910ad055e25d815682870c140a1486588c22c5a417c179168920b62348a42902322cc45843f78bd20fda400c5e1216d1f3619d88a68f8b00d440844c987e228da1e8c49d07da141c1e8801f0a1210fa143c1a1050d058e270816285f71b94264402985f600a2074c0e928e11f0e0e1903e8f8309ec44b477d8d6a4cea393c541133901ee7698fdb1cd63fe403d8fec8e3309441298dba8dc301fc05c463988ae18e236bc6d7162a1df236ecd9b08d23b6236bcfc11f8e119c6eb46cd9cde3fbc7ee8ffd00f63b5a35ecd851ca1130e003886709851a4e04386e08cff0ae47df463988ba2d6a18acfc51f5e0f9c7e0430996de36d2183c307062a0c2418789408c4f2dac0c982908c27143c00d90a4862b27dc18a8950860f260c53e83071449176e5378315129d162e7c384b48a2f039c0ba451381f204a227ec4fd0a2627dc17d8a3e8a2749f418389f089fb254493e894a86870614374834289f34be46e382431de1133e28a858516fe05ea261c77516c112964578b7a8947114c2784495894a05ea247c8af075910c62d68189107a229c852441d9c7a06ec69d4417807a02721fbc2d504610f6e2b7819c87b318048dc42a985520abc26343b38cee2dea1d7c6070c1a1dd42e643a18de650b43584381a6d2072448a436b8c461bb41a09261099d0d760e281b919e90bfe17f81c7038a350a17fcf1f0392349217ccce30376360a179c6cf168d0b5e07d80f9004d0b4e442832a859b500c2e642bb9c4e349a14ecf47039234ba14bc1c5037233ea143cb7d076508ae37c85c90ca6256a110c3a50272049a104c67909cd081e5ba893d061a25120f6c2ff1279072e58781d082ab10f442f414385e60c2c49d414195962b7c5238a3513be189c0f640cd86560c9c037c221165d01b637693c680d3071c0dc8e7880b70cdc0ba4043853a176a003c06d040e010c37c85cd26ee032c003933b0b6a02ec02d81cb0b6a01b41048007040e4cec06580430df217342d1937700b61b442d0806f01764d0449880690a4e0552037c27b00321ab202dc06d00861be42e685a32136050c06680c7019600240038139024e029c32e82650f91010e03680cb040e001c99d82090b6a02ec02d806f0126010c9a08931268235147cd8e430a4e0502021c05b00da032c1038007267616d405d8043039702a4220851702db079c0f18ea481271bcc2e686d10c2501be036940900b6032c1038007267608242da80bb0126) (ReplayFast.packedGroup 6 0x284a0edc00710ce0cdc5a586cf0986135417341d184d243720e5c5850d05059e23c8b208053059c01490bb041607ac01290e10256076c40586c50dea08920b3c27b0052435c0e590e102ce063414b8175020e4c540ed81d1031a13dc40586c9161e0d520e5c20b21c2059c014818d052e05d408388bf28be13740ed82008123082c37f9172811f27ec772407180821572021c99b13960a844ca4029811e01c43e4802900864dbc04881cb2396292a0e5c08f00e200a43e482970086082c1ad81da808704ac04780710cc643fc08284cf05f900a60488215041e023c03887c9052e059c870907721d61bf40c584eb0402198c300812b05fa09a4854804303960c6c879858b0051072e433808f00e20a5c37e818b025a04ac33182fd04d20ca451a8539074d01c60e5820b03d60094048821521fe042c0c48071011e0a740e880850d6a0d5214ec1cb041607ac01281da84132c4419041cb83962e6c095816703160a5c05341cb86c642a41048043139604ac04781cb053a27e43db81e3146d0d8e0ca81da853b09a414f420981220a5c1048363053a0854a0d90ff1496042430f8408853b082414e436384120244047829d042a01c487f810b06ab0e947dc82bb91e6292a14ed0a9008602a2104c27b03b704ac88b8083031207420dbc701213506b60c5870106a905e629c921881f73d2c19440ad8b4a001c587905881532acc449409d821604548e681b48123001c09592bf052e445c04780910416169c100812b000e445c04783a50aae082430f4091a1521c0449d83a4811f02b407d809d02f202a49b7807128be059c5af80912782023c314820a8123010c05680fb013a02440bcc297042a083c0c585b1025a19f4100409d82f204ac01e807121fe042c54980a926de517c0c480fb015a059c0218571073e02449e0809d22a6273c5a686fd149502460c48091112207420bcc0fb015a02a40958215041e062c83b82fd025a041ca2f82ba81f7059c14b812b01f601c40c484ca82d706545248611118503ee05682150152083c0f9819501f500a64ca89c3137a24d44cf89c711ee00a207dc6fd0316059c095816b01f601044df416b825604b42b58571020e0a5c0b3817f114a03f452889ce82cf05ac0bc812c815b15cc054c297015202b4105821500e243fc084810b28be059c100937511e614dc1cf4167815202b410a818900e2059a056c0a9041a04ac2ac82970086062c83b90a9025a05fc083945f015a151c9ba85371566192c5689030815b02a483b818b025a041ca2f80ad052e080410780bb025642a41b18043007a07440488b0f0a062a4c1cf8ab322a6397c79d8d631ffa3ffc0228b90815b062c0564167841a0a5c265812a815304ac10681ad0b920a5c0db820b040215bc00381db0152219c0218ab302cd02a6054811483b74afca2f41b7840a06dc0ed429782d242f20edc1ad0b9208340c5812d02ee15a4003812b03b600f482c809b010a2c3c1ea8139164e1b3411c81e30a5a38544728d1283b742a40e5c043156506b600391170255050612e92b88087072c021820d21c205042188557074905060e58141041607cc021821503b606b4104c12b20b2021404d83a7074a0024a1687e906e646142f584c283b7072c02191ca8397010c69841678ade224c82c808515ee139c45480cc8087059c021854d21c2083421892be82cf010c2a690e1041a10c40a08215008645c42d3945f0a9a43841068431032604ac0a0859f0b9615bc82c8085003e2bdc2739185169640c4454825d00ce011c0e2806588820192054c54d0fb6082483440438256010c00d807120b1010e0a0812b0416005c1068167008615cc10a90ff031202ac08280a90082009c26580911496454c5a640a98282005c0b380a90085023e87f810b0156062404740a9825615cc10582150156005c9b9818921fe059c10681db052e072c05442978256082c10a80ab0312083426541cb820a27120b3c20b025604247df912f21fe04b436a863301be08540b4856f04022c4c44e81d5004e03ec6204043828204ac105820d008614dc14e821526ea062405584cb1495010e0a0829702ce05dc085829d025608541058017041a076c0e58042853b0a5c0bb8167028204ac105820d0b920e4a14bc1410256082c87f812d042a05a42e49117040105060c59077025a041c0a0829d28be0a5a4e7c17711ea2d3433088ad09962d42314c571031604b4083907728be15ac2b986fd05fa04140bb90a90256132c0e882bb041e273c3148661099f09a481842bb820a05dc100903104d22d320a0c4cf028215cc54e820f031604b4083907728be04ac082903126e6005c0c582ba939f02144e79380953b062c096810720ee0bf40828177138b04aca2f9031041a09a45a68392937f062c09686fd0ad615c4083817721520e7c48381390402230c35a8b0d0cc122760eb820082830504267d077137d05060c5812d020e041483b812b0282517c818818b000e4dcc00b82bb96ae2e6c0488a9c83b70aec9b980bb27ce132c1f289c5113a01146b74141831604b4083907728be04ac0bb820d0282083c0ed853726ea0e4e265820083b7062c096810720ee517c1068141041e005c8549077031604b4083945f02ee023e1cf808f03a1072e5ab839f011f152c1c989070d6a023c1004141831604b408381052152))) (q (q (ReplayFast.packedGroup 6 0x46dc37184b7018e01e4563814d14a6255c5478a91030a1644104414d879207a43b087650ec61f7439f87bf0f2e0fac1a08a6514da253c3118473063e0532104c3430d764eda063c02906962b6c546896f0b2629a41858a48801f01dc01480010312003c1048537148609ec13f8127018e01c213fc57d24250826000839f0a9615640c480070416290c84f82bd059242ec42288f10412031c0534209a2f61a9a0f2c1050a25000603b800082ab055413840a9852218dc8c2400f8586082a000c0290312001c1d383a5007e4c3c00782c705720b0c30f82090232099c07c82630cce2d0c13d83f306e6009c40986b300020e341c78705041602a40fb82e313f625640f2822719f90796559941f12623e32054c1e5015108261d3803f074a06248f6812722f6439408388f304160aec1ad808315e9003e1d3930f007e0e940c48209057a0b2485d82030c3e09fc13d80c70aba47b409390e5020a15f43b585e920960b9428285090a72088459084ed1006003c112838084ff0d24104c20904f60e9c987803f074a062410580c70d6a15748f68221118a1df42a7827e84130e9c01f81890416031c2ae812721ca042410443778cc61fb430e420983d6009416583210656082445888810de20ddc4788875136a195c0ea883284130cac104888111e11a9e8f684ed1642131c112885f12450d2e353834a94e710f4138491392261fa23b5d2bd0ed6145402d4a57a6ae09d20a1c20709da050a007c00f131d29560c9805d004d294674981e31e9d050e89a81429497078c76849b585a60b9246ec50511b90b760fd8b288117022c16e928f1369081e5ba8206912b4c5c0c2939688f322541954311862211e2524cf611a8a15847214627a25e2a0c3134a37946e38c2104c20b04120b4a521c349041528f61068b428bd317a447842bb800e0e9430f82ba928f067c9e9894687a70f4c8024a37837239ca51ac109024d03b60bb80ed016117fe8bc85fe946322a4a164a2383ea2c42502cf4b050a1aba444c1e31d3107969a0888903ca4fda087c115021d27fe6a788e51c99229e02281a6840f229c1034989870a234a49bc98914090c4e161821486230c44189893693f7197c0df4389802200741c447098e1227324fcc0731189025e08f803d0232025a4f7ca93073d27ae67181c91b95089e5ac822682d33e4c7c284551b8d02ce0b48177016604a221ac43504e9274651e81c5038e359a4e7c20114e621024bcc48712f126fe38d9280923f2a9c48f840f15c1263684791852715170e37385c285c706541714987937e4eaa44ec0af11391e2618d878883ff16040ff493f832e2a1219bc33715f90e2e284838a8e47060c391456586b21592179c6d505e5115e0e48aa48187115c06148fd88be436a2e1c40f0b850b8e04582e282c70cc40b147b787d22e8a19ac335164d12ee14d87b6844f12ec4b741d3844e074a386c70d12351c662d8842f930e0e261c4898c862f24fc18b8a188747282c0bd41ed885e07b216fc2df02f508c647e861283db43941d191ed1681039e119823101ce43d20a1c14303da27ba0ffc1ff26c9114622893f887270e4c38c8ab892ef01d44bb46d98d8e1b624e2d3ad275e26fe3218645200d0e4e1258249049a373a007c393001d08be071822e922f245c4df49c39b9209547cc49bf9446371a4d6cf7b1efe18fc7c149a58c3e290a05ac6b5267602d24d1c5a920a5267e22484611f1526766fc901d08aa402a4c9c63121cd154e2a982ca93230a1416a817a931b02c42044989866e08ba4c3c02701622cea1a5c34b0e09260e31289ea92ff0b1c818407d80fa457a2f4c22f0bd20baa4adc95b04a209046d3497d95ba26042628b0292c710e442f44958cbe12522a9cb13111d02d62028403016a500a170c283050a0b842a98174917b06bc87d913a816302c445e494b9ad606ec732402380462672447c88f0595248e4c78a0f13a2285449189e892774f6c222845d037639a2129c25327411256889849f16c61252497ce490376352a491c6eb0ef123e64868921061e23b2425c80d14c50bd65268a7b05ea2602170c17505c226d220dc41b053112e633a884a801f261c4c689891322264c25c800e892b197c7c344818216120436384948977260c25d897c91ef354c0dd8e50892b1b3c36a849491e30ab41198105024d20be995882f024d23ae7b681bd1c7522d682888e284a7094c9d1489192fe23bc20789628db31b3c36a86d90929016e02d82328fd3475c30f86128fb722d490a47bd8f7a27fa3e1c94b14a91ef64d68a208e9b43b430f839c8dbf0c6417e42df8b0a0b7c36f8484896b19e425a473583d61f0a384c4c512690c361868a7d062e2542186c30d0616260a37fc96715a51bd690a86812751180e2ca86028d9b2c4c7df4683810e1cd233ec1e31b31192e980874c8c670054993462981be1b2a241c4630d12120a2c5c6f90a07001c48a43af8df2001c43383ae83970b7c0e5426d96e609b227bcceb08d235d2241c483104d13ae3de858c89bb23c447c88ea862b0c541f183e5203511e623c899684df1354300826e89970db451889a48907421c3814479862e24ba218d3cd1e55011e5cc81e7008d025e33380968727131c243899086c7197c21c43559236248c243892a84db09b491c827485cf1c2452b429d822a120a112c4c71346) (ReplayFast.packedGroup 6 0x1c4e8f682308e0b010451646c394964022353c02d0062339a2a0c78b1339132626382a713d90db670286a71bbe1c142a0836d19de13240f386c30052373c6c792d101762c92264c6a71bbe1324702470f808a14ac0e1923e8d6f1c4c40b46a79c0a1adc2a0836d19de0e543538de28d6f15041b680288d4f078c3538d9e8a83150435b8cee8a83380c2a086c31c091c166f686b70e1e377c70283e50d861c12387c0070e1e147c6cf46a796ee079c6e780591486363c0f581bb23ca1a9c3ac470f83c63812384c00125a11c162958cef102e1ea438e806b1b1d1b0e5bb81e303ce367c02c8dce8d770eb401446b79c0a078c6cf86b3810641fa264c3e51bd90f5e264820a86db0e6c6ef8533006a37b41cc8de3135237941eb83f906da1e7c3d5904d25be48bc6c78c831b3d15066f68d8f03861504702924f103a1a9e38d806a8d4708ec0154697843600a214ac177052a2cca340c2150416169c100465d89264ea2324c10f087918de164857304fd189e0fa8a428b670b2413f4087810e07fc07f83ac8b0b0004108457da06e23422b3c1f70b6515861a480288577135415d454f827e10fa29ec393098d123e0da85110c090cbe197848e8a27067443a889c824f1b3c3638287024d0a163638285126d13260d6820e894b175486444a3865e12f4247c66f09be1b0a224c27b0c1e12921fed0eb0f9222aa02cc1f3018a082c02a8059069a10621f5c6f922e50f8e10a820f21762bfa1e4c27707f90e06298802d049a07140cf435b85724432015cf0f00563c5c1c08e25037a15041f58d2300d61c7440f924f1e3100ae000802b07c63c12015c3c91dfe14dc1ad8d231e1e00b41c08e2500563bac29e87150f564b7c8158f06805700ac5f9834a87930d6c69183811c4a01140dd83c900550f8e1c08e2506b6348c02281bb00560e5477f83c98a660f2491f435b86b600ac1c08e2507c606e40908eea87c700ac00083c926261e7c81c87ab1e1e0e0471283991e0a4b7c8f28f0703d6146424743c99e1e0f8c1eb8f1509923c1a015cdaf00560f24691839b1dfe117c78943c9870238940dd804507920f5422494771dfd11261e4844907e63c52224cdaf0056116c78943c9805636bc1e48f0709463bfc29b904b00260054789845b08923c542778f1089470e04712804503763c3ca3b83e51e310f261c08e25008a06ec78783c91dfe0f5ca3b43c98702389402281bb1b5e3c3c1ca8f0525be2b143da402b80560f2469184a3072a3bfa251c3810ac238921e4c39900570e047128f051b5e00ac78c83c91dd6128c69181bb0a263bfc78c800703c63a0c28fc03f20c5128e6d78f191e0a14b40188f0f070238941cd8eff06de1e7c3d592df1e0e078c0f38e831dee00dc04287ff0b0e4af48a18b1103bd0f2629683811c4a3c1402580311e1e06e45d787510f4e48cc691839b079100ae78284a31dfe147c782839b1a4604ac1c08e25009636bc015870f0e96153c2968f188a9f0e04712804b1b5e00c40cf84ed14860d240f5821523ca02ec976451f870238940dd839b1a45128e6d7803107023894299836f0f521d4c2518eeb0a2606ec69183eb80020fac78c4513806214cc1b7879f2072479436081eb148613b2251c1b9175d0fae0f18b831d050f268658efe87030e040f9848e812b00dc0658a9b01290e3e4df875087030e3c1e484ed00020e0478b8bf301360f541f58d2317da1d443d393111dfe00fc831848f9e32078c74143eb800245d48e891fd0aaa2a6c8c243c980020e3c77b911703c23a0a1d1c0010c650e3e521802922ea47f452185050212189a1c0c381071b00041074381a2e2001c95f435b87363bfa1a5c11f02322db21a1c6c70e02223a058c0b10d6d0d062019053072e45ea19cc6c711b50c8e351869d0c022bca185c6ed0c910bee9aa896285cb3a240f18f3282b32104107414b82b2052a171c5670cb9059e0b3817485c338c40e38a3685770b8402d42ab9b6e37fc6fd866324690a6600388670ca6123c19c8322852317d417d82ab0b761922144c49f094509fe0008214846327bc1d3420981fe05ea101c2d9074507a67da8fa507c23ec20e5c3e910d506fe8558ffc83631c244de41ab82f60a1436d418984ba40ea0a6c19d119e467205cc0010625013602680b881db05c40764127851206c2083c6c70fed03fe2c281dc818f238414c40ab9bd2095480340a787e61aca03cc283011605d203bc4d5039605ea02fc5410355003e42291b88003083403b800f031200a400080ab040607ac0128007018e05fc053803d023225fc11c826704c628f43e68667108a0f1c1ea8131004e017c0ce8537073e29541c68f87020e01e48da856d0dc612dc07f8ac71492049c8cd89710b2225d2093c94914d503fe29b851f27ae079c07f891112764882083c00f031200a405580c7014e0004003817f12fe21140f58025007a0464333802700be0f1c0ce8537073e0e347c38a550a3e1f340988a3d07aa098c133823901de080c0838adb14d225bc1858894820f4f5c0f380ff156624ec48840ff93fe4ee491040c7801e07ac01280010312049c063853704fd031e0038001001e062401481eb004a02ac093857d20be042408380ff23da0a6c1018559073e0dec2a589070272427c1008697122608c44e081cf07521a041d6884505962c840df823910be)) (q (ReplayFast.packedGroup 6 0x139e1068b788603083418044d5841a1a8224dc20d165912661068656890b083459c4473841a20f2229c20d14e9108e10686fa87bb083434943d9841a1b6a1e7c20d09e10ef610684848433083410c43ad841a1b4a1d5c20d0d950e261068666870f083432f4383841a18021bfc20d25510d1e106855c86670834821432d841a1472187c20d09d10be610684e685ef083426a42df841a114a162c20d08450afe10683ac855b08341d542a5841a0dfa10ec20d04390606106818082ff08340bf417b841a05ea0bac20d02e90a460fd940485070834595427d84c240ea117c0f709ad035e23280d6845709341b6421f800227943f640e781ce44d210bc0392075082610b82fd0411085e10b84d904561bf410f85e5050e07ec8ba8125211e500a10fc18b0dfa042472582c10da2087c41d422b842e18bc0008867060a033210fc20d166a18a210bc72f041318bc160944704fd07fe10686ba832b1b3c31a40878692098c3138087023e109457c88be810f08341318349053209fa03bc20d01be096414281950cb6021c0a782df075a18a403b8283163d021e0ca81f7010d01de106865b04b20eb43148677041a096406f8285058a18a45028076832b096406f8285023e065412c820906a60b2a0cac20d050601e4341914303ea07fc2e583c6810f083412c81950416021c15f8351000208bc115820e84130ab416285c91089073e10686830601072e1c389a28207117422f836c818b072c7f483dd200101ae6e6806b1b7a000401f81e320c63652035cdcd00d6338c081805103c603146ca416387ca073a081cd8302c636fc2a1804b02061e7c3d5838308d6370c96f8dc11b8e2a046e2843d1b9a078c3018d94820700d40818dcc82c7370c6c18dcd07ca058c6e581cf8b76015a0b1c06b0732338a081d0cb1b8501ae0358dcb02064c443d0870b00c227ac91082391b9a078c6ca802f00021c3c6c181f30fe6083c2da84cb0ac61a1431e85f50fca0db2081cdcd03c636540358dcb0a560f7c2c98dc1107e146439a8d8280d737340a6806b02050536030802880d701ac03080011b9a083c10a81f503e607dc1a883531b060be40a682390eb10536106836704f60aec0a684f309da1b020a6c20d0a6a19648a68601078e0532035c02f00c237342e485cb1b8600a486587a90e3a078c6ca806b029f08342cf81f30036049c1044149841a0f62035c06b1b05040e0f18d9481af118c1b640d58a6e412a051c001209d01be0fd917080b3083402c4049a2da42ec051804901ee4564037897312e2253c4ba86e5081e061c4ae856d287e495c25b896b12da188c06a8347055e24ca06ac9750cd6253c19680030f22201c2db8ac7232901be051915901aa29bc57186ef081e2aa42b69257096e01ba06ac0d701aa45bc53540d58146053c06b80a30292103c06a925722de299a06bc0a303060124000886701ee063400187950f321e443c987dd0ef6210c39f880f02060524373840f01aa475c92b86b50b620dec5338ad7077a15b4a1f8389065a0c3c25b8ac90296188c1488a1105ae22ec51982a5020209f438f84730bb2499406b8133043d035606a8aa08293035456a41038f321cfc09a84c128a9028e8ac800101450356266856c809345640008049014723b4490891d217615b448688f9096e13340c283cf1231012607b915900060f5485d856d101612dc26686e301aa01244b98971129e24e44ba896d081e061c2ce866b12ba036c4b586231266201c15789648093202c371804914de01be56c8135137101260c180d510161b1436386e301ee000c0248ad514ce277456b840f22de028c2ce8aa10f2a1e443c980db0ef6210c3b3880f1592434431181cf052247ec5088a4500de28cc152810104fa1c7c10b937c80930354024896714d50356196833313ad0126207866b0306202c36386e301ee000c02489e113b2275c06d830f22de464c4ed87910b6e16fa024c66b026a060c051859d00920bdc2ed830f00de296451580db02c62992024c04912ce29b2024c59d014619ac09a8183031a012439b879110a205248b790f101de29644fa80db117629940b18a2a80931674051866b0ece1fac38f880721a220e424d84990c461894917804901aa1eec08141ff841a07fc104475f8c820db2252c74f101a12921c7c255071d1d6629688e480270fb40094751881222420f0c1e703c23672289c51327bd1c1e24e903289274e0c438443f892610fa2a0c2770c3d070e0e18706882b105442f444f8a821e2c233844f201d1c6e0c2925a8d5f1b5c432863908ca407233ec88308c2116c7cc40bda28a11b405e87d08c0743cc28c86af1639160600090628acb0fe42bc85648a27079c44444ef8cfa37aa0f8c59d03e1088e288822303690f461f9809a80270f448258013002a13ba1c7c03114c20e3c83344ab8216199c38d44558002026a06cc2550a52175422a80d90f9e20d4301417382e612aa1c5c51507150b161628afa8043008428945678b02159a1a5c20d0695072e1f281ca8e97000488b4437841a2162142c6d50509015602a8436859f0c6c167473b8b56227219dc33b0ebd132e29084ca8c3714d446141d384f6074a28dc5390c3512ae0b284aa8717146c1c5471b800228a238ac20d16d9120e1f4848282d714d40b546d98e76287c1dd86d90ade00222c6c8b50b19) (ReplayFast.packedGroup 6 0x1aee324816915321c32357c4c709da19240b48adc8d471ef4509837320d619f2350c2fd253514f6438929a828b000444881450e1912967bf81c71e3511ee57586630a790eee1dd88d288cf095434484671431070607c80df08f5017e2528a6080171dbc81c827903824154005805e8d2f01ac1258ee28c3b3c6c3228f7e884f097c2f084270c3919fe230838e8c9714c41268643240a0e0231cc24d0c824d3a30bcff51ff611b47eb435d86ba071414d82ff0c2e01940f98a3b26ee1fcc0ff83c68c2f07141ae829b05fe001c03292bf0b3d1816084931a8bf7062c21c8b670b0517ce0398075027916a609083a48aff0d4c10a4551940e2542214c86710ea10a22a4cf091faa3fcc4938e5e8a5f16b489e4529a3ae0e32286c14d212234ba256c0c9095913d60bd82d50755025e11c8097072513a612e932a89c7093435144e180020e6c01f906327264afc014807f05860ae4a2f868089bf17cc80e44d59f021a247be44a18c66418c420448b837238847248d87105a3992244c39b005105460a88d930106053483f8ce088e70e5c01444138f8e104a1ebc001136d08d6000805903e60f5a0a8c1e31b71043692f91e4802b0b448ce8b650a2a08d40a88015021a114c831444f91361eba1d9c3b309b5112632784e9000910b608186dc855740043459002854f0594216406980d238dc7a940cb8072032c82c933f01f701fc196405b889201440c58439025243b488681050a22016c5cd8a5707961bf41fe405b831611240948177087240b4886851109e215442aa850521da081403081a100b60ddc0f980fb156607360cc822481f71414288837711ba201426382ab1306224c07d844f13d228544c782a7039903ee1a784d501f6135a224c121022e01442248473015206ba239c051007204840c5800110ce11cc0fc830088e7062c08b83888893014401c811703160e2449f443983160424669438f8a4607241c7443389e2217a215c52d14c21a2432543b3a2aa135a0cac00710ce065419b422b91de24a449641e9849608aa062c0c503d10ce6302829e84df14bc958426d9706011a130d3a91171059e0b3812b15d21f0413085490de609bc5cd853504f601d403980270042082a130c7c10855059e0b3833916f60ecc33f826c82cf11243e0827b0a6a182c21591a706461524130912f0c7609ec01486cf073201cc08e927305ae03a43e5816688571bcc13d88a902f510a62d4804c80f3096c03c8582884f0004213831b042a065e2138633257e0c6c352869f122a178412f823305a2065c29a85c905f215fc34b88e0884f178412f863304690a1e14390a4851f0a3c2aa81b507bf00741de437f833a083a15dc00710ce1dd2106c0cb005106760f5802510e9063e2b983ae8007000c40440f380061ca2072c4730369035e31c86d70d5e035c6fc40d98de60caa058c34905f9025e15d84ec800b14d41c1819c80071e3404b800308be0012001c87d012e000c27092010a7200fc43b845b09161f84825902b209a0f54437909710d9025e43f8097010610ac437409780024162002c4e1256e1f12001c85b01b2000c43e845d0f19000e42d80d9000a000c43f400588c21e32001c0d9000a41ac29b850d007e0fcc42d80e510d2004c836800309c603847c38001041a025c058818d0cc6271455f40e5888e1e3206cc00510de216c1ef887d01ca21a421487cf106a1f443d687d90ea617541f9803f09be41ac369853701b221e490f884d10fe20ac4518397031221ec91484f481cb00141ef887d07e600fc27184df09c2004c825850d01ca2a8c5698acb086602c2072c3df10fa00141f9803f209614dc43c885b09c613840728a9f01e61cf43c640e5a0da0fcc06d843922061ee425080e5031e0dfa1efc00510b621bc29484df006a109c43483df06e21e7c82686a110da0fc436543df884e21a41ea83df10da1c1c215c1e30c2d109e01a84df085210ac21383d501b221b4911887e800b216c43788770db6001443e83e90f3a1fec3d28368800b21dc36d886f10b61e3434480050a6e122443c4005807e412c81583d5000a21b2244c6bb105612241cb887a891318fc27081c909121f9c3f1881b106e17ea36dc85b08b21e32369c4e309c229fc54680db15111b2e24e8a8a8d77138431f87b1243d1a861ef90968d2744fc0fd82be8d070a9430dc61b053d05a6035899f02d119f633e806a88732adc21c466d8a0609fa008c011003627e2335c00122da19b2333c6c71015197e1c6916d13bd195e04481528c6b0004842449b88e6126a314c6ed0e221c6a312c00f0b92186e00786058de605220d5c2d103551136226844f1be20db2301c75b128d0916122836d048600aa122c24511911136227899d06da11346f746019c5606e40e38e60895706e40e38e76841b083425545db841a2a5a2ecc20d0c09123e106848e8b7f083454d4089841a02220b3c20d02cd164e1068682851308341444323841a0c8a1fec20d07f90a661068298812b083404a4203841a080a0d5c20d035501e610680788577083415d4097841a025a045c20d011501c6106807085bb083416e457f841a264224ac20d09291206106848086c708341b1426f841a09ba28dc20d0a351576106861a8a3b083459f416b841a05aa071c20d01c5146610688a089e3083459044e9841a15fa20cc20d0831)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc10482fd05921bf43548b4d07b2023c50943f787ee449c33043f780521a7c303860d033a1a0c1fb45c381ee170a351c9130e19170e350891b0306170c551818b05920bf4104820f00521fa405b891300ea2c42350c66b15b51a5608f807084b3121c12c469385e2024a343c103105119d67d98e4925b6352a09ec13d05d5197e0d7820a875716dc88840058b96001216cc3ab0e8e007c16c86808a3b03dc3864317951a0c5c85d8a52862f000419e8a8d22da0852110d43f041505262e48148836f282c2e641af8002026c04a820506921c0416182bd0592062c1a581af036e17342d18220835f000495f81af0c6645b42ac85c9029224dc57484ed132a0c5c1f991ed0a3a11345094317800218cc49b84ed098e45b443386750db2147411289f30cbe0c5c50c8a0f13d22e1452d86870ef119d600092bf0e2518c637e86308ccf1bf40ad45dd85e623845bf45ab8cd62722157cadd055e26f22aec66722bd0d562df91d084b300041aa8259155908b64bc89808167467444940afa49229ca010c02900ea19d4014820921da00845a6820101962d9a010c56b0052082443380210166251430840218ae215ac014820921da219c116801f015e1cec010939d0d0200642ee818b05fa12a4194422d8ae615ac014807300ea219c013855d1182006411683290d4115762d5855c8ceb00a410489b700e6153c3e48841003e47422a7d0ed07f90fde03a87c9094100960f58025039e0802054c0a923f90b7e0ba82df0a9d0e2e1c580951ea90e2e065829b071640a40e38320871701cc0f4836d07320e6c811834113823f443eb88fd0ff20c7c0dc80cf0056405c73d85eb013a440a1bac1c709490c8623e82db8cc61292169c52d22f90a661ba838b2249072e0e58884848b07ec122805905a60c8410a82db0b960a6416e82ca848b0a041fb869321f508f6122824d047918c645686648a5314fc29385288c5700fc28f933f05d90d2e000834a851f0c84147832a89ab13547c1441b91c2106a314c1e31d6d139632284a480230004433801089772714252447da3be12ec286428fa24e13920edc18b066649b20a5c007013613949388677237e2dec379800710ce0fc4438830f0296082c0ea81da847f1edc280847c801708fc00541c38d8e0a3a017c02f03850a26362828882e705c40b9438b8c620e2a30ec53926cd159e2e48566811705c404546158002219a0a1c2ef0285177e36a898c8a470bdc417403388ba00ca255c33d13550c8e255889885131b44144414b8a6a0c8a084c183029502a608480a881170594045430386061c6216ac32b064e0b54138423d86da00ac11e82448a23064c2888523036914a60e3919f10c1148e28a85e116d113e614f82230c29138e2ec82728953000443385f300ea288c17644a58cd6272a249c5f321c111ee37b878923821ab2221cffb038e143221bc12b0736198a21ac2cb031a28d2209c95f03ce470a201c50d08be05420c2c185030e23a21edc37307390e462b483da86cb2a1c2864341960a1ddc6ee84611fa10c561de8270800b1724002408f89c6023a044c08905ad0b3628285110c560dda13dc001033a1f4a12dc5390bc20aea0efc6210012156431441bf862a06fa0e9c001116d05a68b882cc82a705ec875816b0cc1051600d9082817b1ba41c88694812700040498373086e0512049c1452056054c05e803b20960f5404983970002445c02381c703c63a6c74f8e9d0b760fe40e94153817a00ec82583d502d20514049839700023c847b78f810a4e071c3229275205620547bb904d07f248bc88b8ea6817b0e6c1cb8f6d02d2051401d827b00e6047408b84a907123e5449f81531de63e2422180bc82d3024c1cb839b007605a482583d51f1e3e444a98f691ef6143481581c706ca074e9288413103105a601d800106e64c7c449414581260e6c1d0853920d60e6c1cb8093074205a429c81df028a443c0e940ed91a610142ef85e101d9051601d839b012605a41d08341072e01ac12d903d0a72077c8ac91a7028a14e40ef903d04f64d9c201826a84b73dec30e825a88074ea421e867522924daa1d0c27508f50d0629c83a103bf10d414f416987360e5c049806b0c7a096c0b494370076198c29c90eb0f92218c815840303bd096e7bf8f651e3612941258031269d077e13d814500e6044c584942e83a72d9c20441698736024c05cd2010cc5024e04982fd04fe0bf41cd858a812719ac039816901260e6c01d812104e614e405c81d306b60a4443883ca83a70b0c105812104e6169c43892190c2a49644e7942d03a60f740ef40b98172024a12cc40f15d905a604982b904720e6c01d827b04b2096c0358073068205a427c8f851f1e3e4c069852320ce124c71f44f987360e5c01d8093057201cc1a09273156609ec12d825902d2124c475940115ba2b2c31f846d1f11124e0398123035e07e42ed85f3091d0d0613d87db01d60f7401340938cd6048408d8397068214e43b4928301261b2c27c4093868214e41cb811b0ed20a7c000839b044a3dec0498529116d0d060398121072e00041cd803b0d5e26b41a086d30d460024a16915f0926089435d46d389da245c08786cb83322aca35dc89307e64c7a249c67d142609ec27689c30c9229c411343418d5e26b424986bb09da1ef445b8a1306e619f41bc93830681) (ReplayFast.packedGroup 6 0x98c063853700821094000805f01be0a140a0810f26ea056202fc2630692046408f8041111e154c36786d5011a0cac893837900e2189c20d402780be006c1a5802681ff020c07f40c5a00e07246b540278912005c02089d10c02014408e813f004e09f406281f9065a0204180402780a2047408b8663138a07041c48026827f12244e88601023a04fc0b8805503f212142aa80c523b6085a09fc48913a201043008051023a0e5c00b832d02fe04fc55589d10c02014404e811d04d2097433189c5075a110c0b38f41038e401a0b3c20d088e059c567846d1e01083679c81c71fe9059e2238acf06c2185c0e38f2e80bf017c00d8167012a0e6c300820d00a20a440f982a7000200841168871042a062c21c88730dee1a7c24d422d8a7213e2106c39b0c020e6c33189c500020a440f983d10bf215b402d853d12f9059e095805f02ce46ec0f981a903c645ac80241678036017c0b3820d04fe001c11641ab85ee095c16882d9035508b69ae81e30a3e1e12106c05f0036059c9ae83490639059e29b8167040a0d2417e912c82cf059c13f41f785020f7c93d416783e607ec0b341df800e13841224167800e001420984e107a20a3a02fc01b00be059c1cd80bb148618020eccecd037a384a05dc0bb23f906de7668ed10c7e3b220b3c16700bd06a676681c91a1d059e521812a821f17242e584f4821b339c0dd8d8680bf017c086802881ff285c10580ff06a605ea02fc01b0736017c062810d8cbe0e32062c0a90c01017e1cd810d00be0314a08410d8736017c062893d021a27f4285825b251904361058093072e42ec161810f04a2089202fc39b0c02017c0d6820a818b0a048fe40bb8872082a043c20b0e0206da02fd1fd000210e4109401b929a3ab400d8239010e3d6400a8efb048608ec02f40878492094402fcf250696374a00dc94d1d5a006c7d980871a962fb43a4903900be02ec06281670d5204320b3c08702ce374c0c0c34b0051059e7db8d4b00363ecc33f8fae818b25347568083010e006c7d98d4b17da1d2481c805f0b0e0fd420b8dd3018a3ec418b845b1f5d043692c85190051017e00d894d1d5a4af43f9805e81773d640f38fb480bf07ac33a401b929a3ab405d801b041a445a00dc05f1df6006c05d8f250c7a00147db8dd301f2093a02fc94d1d5a001400d80bb021a059c7da81e71eb213647928e4903723edc126863d0a620b4400a921504ba3eb402f8dd282cf016417e8a38821b15cc00d40bb803615cc2d9801b8036021e4a686b31d59006e7da80051f6e2534756801b0a1e151c2a5854d1f4239244978167021a07ac79291e503ce40e47ac8749010e29846e9401b9a963ed40028fb7129a3ab405d85c90b96060400d8e490052079c7ac80871ba609543ac401b800a253475681f30b3e01640ec820b00363d6423d83108303352c4a68ead038a24bc0a78f248177253475685750a0e2b044978d4b129a3ab42ba85071f6a059c0fb8181129a3ab45608e49008a00140f38f59233a021c96882d101760f349f041818aea141c0b381eb1a9625347568ac11c9201142848fb5000a3edc2988f25049a0e047d787490e9e190c81c880d0f020ad493181a904ee3bec27f864b0bfa03e434584e91eb1059e4a692bd1d5904367248d4b07021d2481c894d1d5a04347d04153864a1a4a0a4c24b047636b2082c27504e20c6490a408f8cc6271404784c681f320a43438fb708c2374a04fc3cd02062012037c0831405003e2e49374800b00140638488800b0014007806f17361892002c00f000a000406381050292054c07c809f02ce085204fc00110ce182c06385350a9a44b404f85ff03e600a426180730111054e0078625020905260028269020a1a9434f830f001e052453c4105801e01be00088670795003e063856b0ae619543278001041e00840fb8152800b000443380c70a6a04ac039839b000a15ac32a864f0762003c2a7806f0bca112415683f50cf208ba007c0c7025600142b983b10ad601d41cc807316ce0004433875d031604a4180810525fe003c2b3816b80420e32007c16b02b10016063812b00ea000483180c7025601cc002800110ce0f2c5b3853503024dd4007820105450606063812b00e60014000886707962d9c2e4833904022e6c10540058002219c1e580c7025614d42a6912d0b3e1444002809f0986026c1e1907e818f19640638001108a0c4c8dc414b845a25ba063c0a50002219c2cd40a58d460004433889f035e052c00081af22da15642f7853505361964351826504ce182c43383910ad20ae4162863b018e15442e284b7121e02949008951147e29dc53481350cde457403581810ffa3e420c0c1e3144d029625b886709a20604173895114be28fc052813322ba1c8a063c2c5018e17120c0c3c51311031e31084b722da000406381870302077c3cc873f1302317c52641df85ea0cfa0c0c30b24c2496a063c92b03be23ba046c7cb0b26060404680c68d4719642b4800110ce2754002459b8cb20f2e29a83cb24b200142ba41e183c201aa271c59b09c50abe1578a688b8b469c16244e38dd6171218ec1e70839052e18e814a856f0adc2714683800e219c45782a48b8719ec87543f7841208521ecc59d28a5082607b896f041e03dc2e18adf041203dc46a86a317360bf416486fd0052016c1fb88d51736)) (q (ReplayFast.packedGroup 6 0x4fc01385590012050479f8143094a0fac07f8a430825050e2ac8009004e3ff400d942d000e219c31e863f201214e49008a0d028621c444f82c50c3a12045594143803648048008a0d0a72001c90c84ad044d05062ac829b0c8a4a5c252413f8ab2002409f829b038e4a5c2728ffc827f3cfc04a855906ce0e9a09ccabb1bd504be2b983ea825b00e413e40258072129400087c9136e0ff408e8117004207d4012410788d22984398874f0b2a212a081c43914ad03560148557019a4432038c70d23b2219c03e8258809f1a5c124825102a1010622e8490802316cc0278e4b0002219c020801102562d9c01d839b0602198c29c8867042a1bf4318820f0a9e1cea020c04b0002219c020810300e2198c8758539005201cc1cb865714e205ac4338587258e18c44d340718002040c020804f10ce14dc2b5839b052e429c452807101aa0f041e183ad115a230430881070cc1040e244810302fe010400088670cc61f248a98347085e183c13482fd025e04b419680930926019a096c12d02720e92097c6630082040c1a382690c12183c875804b286e44e49a88227025e11cc1d2412f80820004433811700e6024c0e78852820705dc07ec0010e29013e027804104fa03f4244866281fb013c06f8041058e03f2027c0011076040c29c85e1009e0b1c4008583242223c400f842911961262027c1030bc220ec0008867025204ac5b3804f0c0a00ec2ec825f0dbe170c19d8212820710dc41d804b058e3ca4226805d80020fda02ac2c90b15012e02a805d0a16012a06cc53105a502e684790e4809716cc025405d8d92015402580010592245202ac6370097122405c40178096005c8a8839f01b20724074805d267642b430f859f00aa001c52082b9048a050c27940558206155c02a81b300ba236442f80d702f60a241a8827e81b304bc6a98ce508c2353a025c01710be4544148805111b2012c2ab805501b2040c0b985da820700042bf40d98aae01541ad805111b20a4442f8a410bb605cc37980d9040e13ca025c01700960e72074c88d02061c5a04fc85f0472192404f404b81ae00040258103073239c42a690ed22f22b0c1ad813f0582027c02888d901d20ec2025c6bd1586027c1cc86bd009604fe06b80510a9a23648769179053a10542e582dc8097000442f80d70762012c6c280510a9a2364876917906b60b04074c84523ae03e417d84cd116d012e1d88e511f8e01442a688d921da0d6c14e82c1044a21142669056802f06840dd813f06ca064c00b93bf0682217c06b8399028203a42ed86270c51005e0d081bb0326005c1a0885f138206f40258dd71bb605642e485cb070e079c3d98123023601cc03a82df0c4e078c6cb41598682375c0f3827f06921eca025c34110be118412a888d0002059c21e83991dfa3e8c2eb8543009605641cc8fa310be035c2e485cb06c603e424e85651f4d059e0b383991f45059e235834110be0dec1ac854302ce17242e5838702260e443aa85770f5a1d142f885d703ce131c77e825709e505660ac83408327353c6bb88f6827f040c0de8365111a04fc0b3c341000205669688140827f06ec2e485cb10be0d04097838703c610b41ee813f0283079c279413f90be035c31382030246176c219847501d104be08184f6823f0d9c097852b0a4a001480240dd88b611641b6408d80160232047c64309490236000805fa22e104a016c68d0555002e00d8027001602340168121074a155c13180550d2900b6065801b004e002c02f808f0a7209a42138f0900be1c147f9808d074a358c2868ffb005a08ec3ad87490ede1504203408f8036009c0058141011b0e6c014808d04c6423a046c05f0736358c016848904c6031c948870528be3ffc78483c91fe5017e02f863d011a023c13491a90e0a264a047d1390082023c38280fd24e603741ca89c500aa0872047c63d0326010413189c50a6e0e5406a927300fa457c28a9113077e01642ee408d80be02341318269138a15341cd852f145d0236020818900be18f407e80dd011a0e547dc808f023e271410e83ff0169047e14f86a50a35023e7dc908f120e100410e85de811b01040c4808d00be18f404781d10ada2aca047c63d011e44b48b68a2e811f0e9409089c4811b14dc29c85a9011d017e020805f011a098c382811f01fa423c03884a5027e0b04a2f83a4827f155c34d90af2149023602f84a50082023429c826922a61c1400283a504d2064c14b86b9066a3ee40e58881128502363318b4d11ea07fa02fc0510242017c1cd84a50cc60ff408e8539084e1b1c03882cd0529017e090826907360b6a005c0270036002c09f81590c7e02341a5805f05b5056604680410b021b0a0a0c663097504fe02f874b07a5046600083d0811b09a4087400b8036009c005808c821f0e8c818408d8696017c7fd8e5f0a1a3ffc29c82690e0a11fc7f98f09047609e449384071faa1dc41cb875724ee358a005c01b001602342f78e5f1ffa297409087591ac5023613180412075002e00d80410312006c02f850d0bde397c4e28f0900161dfc931400b9ff6397c005850c80bf1384244808d0ca60004433805e811b0004382853710ce017c046810f04c6017c1a482bf0cf622cc192410f818e1b442e485ed06fd0236329865b04c6037c000810f09ea083c0fe8263043a0b049c8405f8692) (ReplayFast.packedGroup 6 0x1e468e80f5001a034c1da865d1a7901e63b780d1048e175c0d290c080db001c0298d351a7635141f280431a4a031c6a3831700c7117469f4043800e010c1ae8053169e34d2029c007007e35142208083000a351c2708001263e0fcc0538d4120b2119c0354007800e019428f8062800f34ec003803d1a8a16ec036804100a501b600382ff0b55018e6a28d35006a019401e8d3b0b76058c1f290cb19ea1ea43d087a303e61d4c3858825257a15dc381868500820bfc6928b0127a6057c31e82390fca351a020c0410881010e0028d46805b00b4021865f0051010e0168063000e010c4338a310de6026c26883f307e2134c31984b70b4e00141e7817b0d6a08142b9856f000e4afc433823100521204179834b03aa217c4b78add14d201b4523402d80c615bc2b480070086219c518809b09a20fcc1f884d30c664afc3798037170647441cc8355267e130c03f832d0a2a01f421d802d0b4e0a0c420402d800e219c37991710d9a00142e4820b0f12217c1de8b9b0059018e003804301360fcc95f86f3213645cc43883a70dc2168c01b933f03b6140a02fc1af0595010e379800710ce28c48498043000a45ca021c00710ce28c484980050de6001c4338a310d62424c03181972136017c00488710416168c44f810f257e06441a682930dc20a1c15383330086073434c4043932a26f449a80f100860542031c6f3014a45cc521405f875e50b4a204053a7ee16aa026c5bb0ac61484577403d807a00dc0008f9b20c605b201ecf7f1f36014c7af83e5009a00f202bc0010a3d014e7cd80010a3e05b201ed22102da020c11c8053007a0d2c78f823b049a3bcc7ce893f011640dc0888453222d014e11c806b10ae092c12a808b1e3e3e742f08053263a114a029c24b1e3e09547ce81990472014c8a1851913a9014e50b808300f20d440298a3b03ba084424c88710fc9014e7bf834b00d6020c29681eb03e6390402b92011ebe18cc8e883e5273a4b146a186b700a5015e7bf80831f2a0f9c02b93931ebd015e7ca808306ce11941b4879f2072015c1fa90f300a618cc4004053a3ca3db413b8229034e014c0228d4280af2e7498c939d1a8609dc453404d85fe4fdc7cd816d008307cc09380fe805f219c01b9063027900b611e8a12804f164c0268418802b0d4c16182bd126d002e0058027008240140f38f7f06960f4c50b85cd0a16015c0559007005a006c6f48059002a095c785802f020d005602c801480af01641328015802a0d0a016c02700160f4c003851e804f001c00280570826017c04187c3010e0d9c03184e1004e0fcc053802d132d021e020800700ae017c04380050826172c2e4814f011a006c00281e71f06107455d806a811b006c804935d0271021e0a0804080af01040a0804106960d245218005000e1a9c02b86c309de021c0ef854d0036270423492bf013606d493d83d504ee0dc43cf876f048e3a040f18f0c810f010452180570b9208041a5917a80af01041a586a70692172c2e48005000e189c02c81ab0a3e006c4e0805701f20dba02bc041069649fc35380070b6a1e7c3d4875300ae067c086894b047e021c04688cd1ac902363b78357010e347c67c8d5d0bae091c2bc81a50e85021e0dd88df1c41015e804935d1115010600580070082015c1e94041800e015c0208a03000a1b0c4c28573011d010604680c5000a03242a680870d86280c01380070b5a026c1ea80fb09de41bc3d287e7000a1b0c4c28643008103ee38a811d005103260038029006e4cfc06480fb20b103260438a03011a031400286c3004e0d9c4c286430ae6172c2e4811f000e0c24277848b16ce23f426382f70d02033c08140c580160f4c02c8600811b104c043c00700af2e0c014402d805a1352017c00706aa46ea005c02f027e001c0f181e700ae006c0648087034207cc046800b0189021e02b801b000e00bc2d3803f0941015e09f81e703c6156401785a710e2081400385b501360f5498980570f521d4c046832b047225545f692fd010e2c6c50180951a1d023620981f31c79021e2ac802f0b4e21c4102942d000e071c04381f3170646ea043c4131692280a017c143011a021c09f8559000e104c0f1809b0c660f540178ecb02ce056426784ee82cf225c0ec415988261aa409f81e30036056422f8ec882b3104c25f87310ee6280a017c007027e021c0a1809b07aa18cc95f81e30036219c2da84b707ea086c687802f08ae384c99d8eba82870234043800b8ab2104c0ac92010bf204fc00380c903c63b041f0857906ce002c6cc942d007e050c29c85270b6a18cc0b3868510e2165c15d87d51042173c4f38ec682cf480411385f882b34804506414390ce4afc584408d810e04fc003808d0192078c20980c586ce009c09f80070b6a002c1e880c4811b0234043813f000e006c0a181e30d86026c0a083d5169e3a320a1c08d010e04fc2ac820b0e02173414881e303b10236043813f0ab216d40a1808d0d4e059c00d815903c606a20b3c08d027e001c2da83670192009c0f180c59b323b447658ec10af20f84215408d811a04fc2ac85b5006a059c0e481a9018a35942bd848282cf00d409f85b502b3078c7688ecb07d21a242654143810e04fc2ac80070b6a026c1ea83f300364c4c3d0870b03c606a40db8562810f156404180868283001c1aa413f9ffa))) (q (q (ReplayFast.packedGroup 6 0xc3202ac02d139a015401681b1005206bc01e82c7094a4d2c4de82b9133624d44d0809912ce466c55989c702620e9c89c83f3261e0dcc0784055805206bc0168930807b0154946803c80db0fcc26d403d88aa060401481af086a439402a802d285a0e9c1b9803f205641ac2c084b3044e0cac17582f100d6000c01e8f990cfa0e3a02ac02d053e01540144013802600a401b85810861004e014806f002600a403683ef03dd01b6036803b0b02078c745406d872e0ea4286803b0232032c2b6815116ce10142c08a5105ca116c4cc401380523cfc1cd8f51072e3ccc29f850d011a3cdc2938073011e05b4331847d06420c8c04e809b07da004c7a1844708da123454a806d0fce1044a33409b8a1a3d3c2b692ac811f00ec1f7903c811b00a479f839b0a1a0ea41cb8f3307f202341918051013a02d40478151013602a47a1846d02c102a60288397013a239c924409b8a1a00a41cd816d0cc611f42308aa6811f0e5c028809d1e6614341cd808f0cc611f4558846d1e861c141118f86811f0e6c7a883971e6614fc8a991ad07aa04b47a180a908da07cc1be844f1d2d023679f83971e660fe41cd8f510752023c04d808d1c69026e1cd8321072e3ccc2868051013a02d48d689b308da3d0a047c39b064214e479f83971e660fe47a8850d075200ec0a88b6701da00c40468e3500a202740a589b308da3d0c21e84f11362001c0c69133269d02361fc853f0a4e4b7c27587ab03d6205431a855e809b002c331404b84fe45b44fb4023942627b450e897b1435006617e800b15ca19cc338814904fd002e002818f009a00a400580190016181c30682bb04f5002e30780050096126434f86770016024c01d903d22b20bf427e400b800a012c24c81210d3e002c047809b0972064c011404d8ca2087a025c60d0c0e183c1bb90eb0c1a023401b907f0b022d42005c6070c1a066c0054019800a1f22005c69d0d52183c37880e7000a037c354806b0de21834303808f0016183c061804b0d3a18f4342803d073a108c30f80190aee05c4794804d08be38e41af8726809b00f40268f9082e300f4035896102fa01367ae8e3f07ca0132073c04b05fa00141ce83a7228e0474396821916461612005c04b05fa002c00d8f7b000a0674222845f073a3de424a806a81bf037c303860d033a0aec1c640df8d520bf4306869d0de205ec046862d0bca1aa404786070c1e037c0b880e70b0e17dca17804b0327079c0be417181ee183c27e40df8c1e1a7437885e50932037c354817105d203dc27e417182ca05bc0b8812904324382047c193011e1bc40d682a50cd906b6303860d057601720cdc2bb0d0621c20c9c02d033d023e02e808f2859002e005858482ef002c13f410d8a0e04320b9c6d5038505b61c58d7c82c706bc0d640df81be15f20a5c5090a2104f60e38638821b14540c9410382da50840b1810d081e130455a40e5a21a438407240d7827a135a006c6fd001900d68eb80c48067001404a806f0736006c184800b07620f54343873103720e340198e6503e61b0a019c00b06120e6c00d868707620f54398827f067a01bc0dc838d02060da43d48783006a190c01982b30baa09dc06b90ed098e041472e41039cbe07cc4c2406f80de41fa06bc00b00b902b63af8150804f009c014807500e60e6404e915f0daa05dc1054027821615bc00b8205035a062c8548129004e01cc1cc927322be05cc0814017815a00b400b810b0442171c0d78b66802f005c0a580ad074e45ec9878544802f005c0a5916d015a00a4063917b216a15141ca89c1076606fc06b8a8d137a0ee41d1822708763f046fc900b03320c7a00bc5a5037a005a0a5c5a50379005e056917b0a8a4c3c0cd916d015a45ec09581af053616941d380c71566005c56f814b08aa186437f8a68838340642309026837b2c3c83f41bb8bc60be20dbca7d16060dac57841b5848236920d9c61512ed0006000862a805f000401740278002009a038c00100e106ae30a84b08353185431841a78c2a199a0d2c0010a39067e0008208832f185414c4021800200820c2c0010309022630a808881db185407641938c2a0eea0adc61502b505fe30a85f282ef000425041738c2a195a0b6c001045505ae000826c82cf0004370416380021d420afc0010d0105660009392829f185416b41498c2a0b8a0a1c00107c50506000891e827f00043de413d8c2a12d209cc00109b9049e30a828a823f000495f41118002102a087c001118d0436000864c820f000420641038c2a0bca07fc0010e1903ee30a8a0081eb185418040f18c2a262a064c6151615031600088868187185418240ab8c2a1842053c6151189006630a8018814b0004411409b8c2a2042047c615115d023630a88ac8117000499f4087800223fa03ec001121501e6000890080ef0004482406d80022492031c00111f5014e00088e88087000448140418006072401e400d800a1992003c149160d000e69d8b19000e15640298d35006a14cc6a283e5008634940638d47001a3504231826f0d121e940f1880d1a0e298c68e807700d60954427845109f614042e785d10ba634f424180eb0b7a16dc001843f0185003600380531a6a34ec6a283e5008634940638d470a6600d41ab806d07e234e4220808300c601044138cf50f3e1ea482687330ea60d2c035825514c2) (ReplayFast.packedGroup 6 0x244a004c00900510036011807b0172005c2638019004601ec048802b077200c43fa800d0056008c03d80310fe21db4a1f940d13a626541ec89ec801b286c05a8741143a0bf400682ef13da25041988101030604d425e810901e5006600c879900761e3c018403b80321e443b38023005601ec00b84c70d6a274c2ce8839034213644f681a3132900c60118941002e131c02e807b01220ea41dc8a1d097a00c424b4019804625040258017098e45bc8b08a2505de0062018c41f08420edc50d402b80ee008e00b80f7098d005e0158017006201e401191b100fa018c2c780870c7a4d7c24393848063008c00b802b00c6036c037402b802e008c8d8807d0c7a021c9af90bb00a604e402584c5030a15b426680bd0085008e03b80178cd6005c048807b22d2009a00bc66b004618f4509807b287e274c048838525fe04340858a1f24e650340cb8995117a1b5400b89ed073a068c30d9150804719ac50e807b081e18f450d8023067a061c1128a130056082c35a83a910ba2502015c4210c4618f43f787f10fea1f743b6879b08e225ec237808f02ba0dec15491d70b1a07c44e94023809619ac50d8a1d0dd618f41128a130842008c2f7935f144a1bdc3c4894113e212f419785990b6e0d8c80640238cd6284c31e82250096286c3118a1d0dd6250425e802b144a008c0188137065e1fbc2dc9344806319ac50d8a1d1426108431e8225009627c4167878904c24032011c66b143a286c31e8225142625040158a250c461bac2dd85b70c8e128c42489f10fbe26ec011402b897a188c375863d0d0a055c14f84d70d22332c1d540138012004c23e80ad007600ac004847d130e0e5c01881e300ae3b52018c6410b7614a47ef402b8012004c23e803b015a191401580dd02320702015c0090026191423e803b072e190c7f18987015a00c406c81e900b22af430180cf01a603443a49015005640e42f580691cf2479447181eb04ee08cc082820a80d302ec04e91d7006a0294024808c80b30024009864308fa00ec4c3839700d202ec8eb80aa807707a401d86430c8a03a47e786c103ce078c03483a100b23b8201dc1e90076071c3208fc70d8248841f280f8807707a40748fc30d82079c0f1941900760e82009c00903d2198c26382750126004c1ba80e91f86407c36081e3283200ee02c8ed48027024c0048663072e00ec0628add21760e5c00940c59ffe3fec7ea8de7006204f201dc00903d2198c2638397007609c498781190116113407580af2752045437a84b2812700240f48663098e024c252827104ea071c00f8847063210e490a40938cc619ac56e40138416475c0494009806e160401b8061002600240658367011605140648b67003e009c0c584392176184c19980c500ce00ca064c0cb00c2004c1b3801f08721d32004c06100260d9c286800901921e1c07080731556047408b8389029d03260308009019209a40b540c980c200241d18aaa818b0e743a68908815b05441b680ad0c8637ea055c0ab00ce044402483168147198c5a683990066102405140c38586007a006c2c10c5e003446b40b98d6a009a000c001020500d60008034802300040084071800201c205ac001033d02ae00086a080bb000402e40a38002069204ec0010b55026e0008142813300044d7409380020502048c001027d023e00084aa811b0004087407b8002074a037c001020d01b6000884480cf000407f405f8002031202ac0010145010600083c6807b0004384402f80024a6a016c0011441009e000838c803f000413f4017a54251bc88940098806004a000c001006e00b400b801f0df204bc2b985cd0012168c2d0807313c6511c0b380ab0b7e293c2ed8123023606cc0bf813b024e28f40a9822f07e9007e00f8163000200bc01e916d006e00142c08027072609d402589950552011a013c0cb0001007e017803d005a000401385690ade00dc2e480050b9641fc2c0801f0102032c0208439032a0c54194404185aa11e419b8326805f000401e802f00e645b400b8037005a41fc2c08455010201fc04283d5001250b402082050e02062c2e681690666168c35f926d07b60464064822700f60b845594041a0fe01fc04080cb010a00dc2c0807300c20cac193815f019a0bb406a809d0e9a097c1b3811900261a3c22682ae805f01040b1800100e600b4a16802f076241fc033808501260fd2020c0010196000401e80370b02058c8b6802d00da05ac449851303c2117c157403d812a000200ec4e7056d000601e916d08aa000402085690ade005c016839f030243948bd801d068a01541fa81ab010a0fec9638ae680ab0fc406b401d808245b40008017005a015426b849f00be08c400e81bb2205017e016916d0002010402a84d7093e017c1cf405588aa01041cf80010ad215bc00b83f5010a03ec02a805f88ea0be202ac11f0461010622a800109c24c3c8b6803f0ad215bc01683f30082089c06480b901e101061f980290002031c2b984e122da0e5402f8115005a010450984c7144a089426f4041800213848b6802d060e0fcc01480010ae613848b6839500be04542ac829b005a015402081b715bd01560008029018e1384016832b1f3101062fa935f15b900f60d780288003115401481af012200a401e81af005a50b402a806f0082095c1938001074d01be01481af005a)) (q (ReplayFast.packedGroup 5 0x3c1cc83b1007a00ec00580cb0066027c055403b800a2d340068571007600dc2c0858907ae056a01dc03b00e6022201ec10d23ae069c105403b800a0e64007811316ce0554051400f801e122433583950a6e007c01383490162475c0208071002a02ca007c489001e02c40bb400f8912031c29b839b001e007c1a4835106a60b0c15e852304a6002a016c19900150076125806a8003007c000801d000a44ec0168019069e0d341a4802700520ff40fd80370706022c21c80e5093614145c6402d805a007404a8001000a2abc01682bd003d00b600f80151712007400f80190076178401680050002502400a833d0a26011c22a83d500ca205c3d48783007a08e41d1823704ee0714158403d802a0e8c962403b84d6013c005402d803e005400c801d00a20bf40138873031607e40948439091e16b413585168003007c01d803d21ae006400e9201005a04ac43982a708722d9c1488235072e02a425789a510aa0004209403d8076007429c801f06a6009c0fd838305fa4e9201dc03d004e007c85d805b00510076016801f004e015400c801503f607e400e803d069e0d34018817302f6038c1de828d08960e2401d845502b20fd201dc4a7011500c6138823d00150076011835306a20072016c08520fe009c0fc81fb003e005422a83ef003220fc0168031008e0d4c1a8803b057a2aba00ec097003a002a01dc0050a9a025c0fb8273001500c641f84550076009c00f83f103220fbc00c803d02a210c45288465006100ee209803d140500c603381250fd100b614d80288057092c11d81e31b2100661a580cb0051005e161800a802b00540b2816f01fa020483f90e4802b005c00a80290d66062c4b482ea802f0054014802b002e0c6483f818b00fe05d4196829f001608f4009806d0c09005604a83a30586062c15e834b0016006401e84ed0bd2285c00a401985860064015c2c900521acc010802680470e4c13a800a80330a7c00bc31b10e60c6c33b90d30dee1ab40029201012a0e9a005c66b00150036875800511e9002e00f8077005a003400b800b144a26540118019017d008e00b829b029900663928831038e1702005c33d002e0a6c016800d00ee1bdc4a0818300320bbc39581330046002c01488f50d56018425b90e28047006419e872b069a0bbc4ca8077002e0a6c4a08183005a00342648023018202fc050806121c222fa011c1330e421ce40a380ef0871006600b829b10e5005e016800d132a005c004801f0692104c02a808326ba46ec2c880c708f6289200bc009003e2654030802d001a01dc16482bd004e131c2ad80171412138c4188725017d005e05b85db02fe) (q (ReplayFast.packedGroup 4 0x40ec00f8351000a00342b0803f00220af4872917b014e038c04185e8801b00140068011003e00a4058818b057a01b447840118186001a006c027000a007c014835106a60b0c15e85230b5e16c41a581ec801300040028b80800f00a4002c0950022002c00480050196004a002c011001200140068007004e00bc00d90bb00b6002c25282a1225e266a00dc0390311001e008800b001207a401785fb000e1acc015400d800a18f401d800d00e60094013400d8076198c026800d0022007c0138329031617ec254401384920072008c0cb018600b400280130012006c1cb8073054e2d9c29c8239003e026c0c58b9b21760044199817909f2482c5598548803700240168005003601d4039802f004e2d9c153823903162e6c19981e501ea026401084a500621b04057817c80633f143228fcc803700bc002802700ea08e41ea92212176062c0f2830300be006a010c0210a76075c0d4402d800a0ec40078033073200b4013806d006a46c42b680490aba133423b8962805b0b1c01d4015802a01aa011c02304a20d7a011c1b500d500561218e1e800b0014004801f058600b2002c01f004e00dc14d85812176001402d832303c600f2002c29b007601b4002801f003200545b3802300620d3421c85d8807b179c0e381b91c3100ee01480050ae2) (ReplayFast.packedGroup 2 0x8aa001c00f802707aa0d2400c80090002005c00684ed0006031c0e4885680030d2400682c30016008c0018533247e000402280048013006400783ef21761ad4004800d00be0b0c4ad800a800b003400282510cd10016006801480070034002800304a2090466f400d800a00a4006803f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30408 : (runProg 6 (evenMask 217) (s30408,get4 s30408 0) p30408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h78 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R (R Z7828 u104 104) u118 118),(R u1 Z3 1)⟩,⟨Z1181,Z5557,Z1181,Z1181⟩,⟨Z2022,(R Z6474 u108 108),Z2022,Z2022⟩,⟨Z2989,Z7169,Z2989,Z2989⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4182 u78 78),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1369,Z5791,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6624 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7416 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4820,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1509 22),(R Z5870 u48 48),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2518 49),(R Z6777 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7598 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5188 u48 48) u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),Z6244,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z7055,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,(R (R Z7716 u104 104) u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7847 u108 108),(R u65 Z29 65)⟩,⟨Z1262,(R Z5581 u48 48),Z1262,Z1262⟩,⟨Z2084,Z6520,Z2084,Z2084⟩,⟨Z3018,(R Z7325 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4354 u48 48),Z300,Z300⟩,⟨Z1398,(R Z5818 u106 106),Z1398,Z1398⟩,⟨Z2328,(R Z6656 u108 108),Z2328,Z2328⟩,⟨Z3213,(R Z7439 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z605 76),(R Z4888 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1547 u78 78) u86 86),Z5996,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2542 49),(R Z6816 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R Z7641 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z917,(R (R Z5264 u48 48) u84 84),Z917,Z917⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6288 u118 118),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2834 127),Z7095,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,(R Z7734 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1293 18),Z5662,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2135,Z6560,Z2135,Z2135⟩,⟨Z3086,Z7350,Z3086,Z3086⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4498 u48 48),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨(R u76 Z1430 76),(R Z5834 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,(R Z6688 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R Z7461 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5111 u48 48) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z6108,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z6835,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7672 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z979,(R Z5298 u84 84),Z979,Z979⟩,⟨Z1906,Z6328,Z1906,Z1906⟩,⟨(R Z2882 u24 24),Z7120,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3686,(R Z7759 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1324,Z5730,Z1324,Z1324⟩,⟨Z2152,(R Z6595 u118 118),Z2152,Z2152⟩,⟨(R Z3120 u108 108),(R Z7380 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4710 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,(R Z5850 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6736,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7487,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5167 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6144 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R Z6861 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3530,(R Z7695 u118 118),Z3530,Z3530⟩⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R Z5492 u106 106),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1932,Z6420,Z1932,Z1932⟩,⟨(R u113 Z2947 113),Z7142,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3725,(R Z7794 u118 118),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R (R Z7832 u104 104) u118 118),(R u1 Z8 1)⟩,⟨(R u88 Z1228 88),(R Z5562 u48 48),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2028 u104 104),(R Z6486 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2995,Z7295,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z233 65),(R Z4206 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R Z5796 u106 106),Z1376,Z1376⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6632 u104 104),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3194,Z7425,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4824,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1513,Z5915,Z1513,Z1513⟩,⟨(R u113 Z2527 113),Z6783,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z7613 u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5223 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1798 100),Z6256,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2750 u118 118),Z7062,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3593,Z7720,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z7852 u118 118),Z35⟩,⟨Z1273,Z5586,Z1273,Z1273⟩,⟨Z2104,Z6536,Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z7334,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4374,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1405,(R Z5822 u106 106),Z1405,Z1405⟩,⟨Z2338,Z6664,Z2338,Z2338⟩,⟨Z3222,Z7444,Z3222,Z3222⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4894 u48 48),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6007,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u49 Z2546 49),Z6820,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3405,(R Z7647 u108 108),Z3405,Z3405⟩⟩,⟨⟨(R Z940 u17 17),(R Z5279 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1871,Z6304,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z7102 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,Z7745,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u18 Z1299 18),(R Z5692 u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2140,Z6568,Z2140,Z2140⟩,⟨Z3093,(R Z7355 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u70 Z390 70),(R Z4538 u48 48),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u76 Z1439 76),(R Z5838 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2369 u48 48),(R Z6696 u118 118),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3250 127),(R (R Z7469 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R (R Z5131 u78 78) u106 106),Z694,Z694⟩,⟨(R u88 Z1643 88),Z6120,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2622 113),Z6840,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R (R Z7680 u108 108) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u18 Z986 18),(R (R Z5307 u48 48) u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1917,Z6339,Z1917,Z1917⟩,⟨(R u88 Z2892 88),Z7124,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3692,(R Z7764 u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4006,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1333,(R (R Z5734 u48 48) u106 106),Z1333,Z1333⟩,⟨Z2156,(R Z6603 u104 104),Z2156,Z2156⟩,⟨Z3124,Z7387,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4754 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z5855,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6742,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7576 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5171 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1733 u36 36),(R Z6152 u108 108),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z6867 u104 104) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3538,(R Z7700 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z5514 u106 106),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨Z1941,(R Z6432 u108 108),Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R Z7155 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3732,(R (R Z7801 u104 104) u118 118),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,Z7839,(R u65 Z19 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5567 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2046,Z6492,Z2046,Z2046⟩,⟨Z3006,Z7299,Z3006,Z3006⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4238 u48 48) u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1388,(R Z5801 u106 106),Z1388,Z1388⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6640 u104 104),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3198,(R Z7429 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z4858,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1517 22),Z5959,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2531 113),Z6787,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,Z7622,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z794 79),(R Z5229 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1808,Z6272,Z1808,Z1808⟩,⟨(R u22 Z2768 22),Z7069,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3614,(R (R Z7725 u108 108) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3831,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1283,(R Z5628 u48 48),Z1283,Z1283⟩,⟨Z2121,(R Z6544 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7339,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4450,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1415 u12 12),Z5826,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2344,Z6672,Z2344,Z2344⟩,⟨(R Z3227 u118 118),Z7449,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z618,(R (R Z5062 u78 78) u84 84),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6015,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6826,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3418,Z7657,Z3418,Z3418⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5285 u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1893,Z6314,Z1893,Z1893⟩,⟨(R u127 Z2852 127),Z7107,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3647,(R Z7750 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1305 18),Z5717,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2144,(R Z6576 u104 104),Z2144,Z2144⟩,⟨Z3101,Z7361,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),(R Z4634 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R Z5842 u106 106),Z1478,Z1478⟩,⟨Z2382,(R Z6703 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R Z7473 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5144 u48 48) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),Z6128,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),(R Z6846 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z7685 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u22 Z1025 22),(R Z5424 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1922,Z6348,Z1922,Z1922⟩,⟨(R u49 Z2914 49),Z7129,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3699,(R Z7768 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4130 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1338 u82 82),Z5738,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2212,(R Z6611 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z7391 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z478,(R Z4767 u78 78),Z478,Z478⟩,⟨Z1501,(R Z5859 u48 48),Z1501,Z1501⟩,⟨(R (R Z2502 u104 104) u108 108),Z6764,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3291 127),(R Z7583 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5175 u78 78) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1737,Z6160,Z1737,Z1737⟩,⟨(R u100 Z2687 100),(R Z6875 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3555,Z7704,Z3555,Z3555⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5528 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u70 Z1959 70),(R Z6444 u118 118),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2968,Z7159,Z2968,Z2968⟩,⟨Z3738,(R Z7815 u118 118),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R Z7843 u108 108),(R u65 Z23 65)⟩,⟨Z1236,(R Z5571 u106 106),Z1236,Z1236⟩,⟨(R Z2054 u48 48),(R Z6507 u104 104),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z3014 u106 106),Z7304,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4314,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1393,(R Z5807 u48 48),Z1393,Z1393⟩,⟨Z2318,(R (R Z6647 u104 104) u118 118),Z2318,Z2318⟩,⟨Z3202,Z7434,Z3202,Z3202⟩⟩,⟨⟨(R u76 Z594 76),(R Z4884 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1527,Z5985,Z1527,Z1527⟩,⟨(R u113 Z2537 113),(R Z6791 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,(R Z7632 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z5236 u84 84),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R u100 Z1854 100),Z6283,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2806,(R Z7075 u104 104),Z2806,Z2806⟩,⟨Z3618,Z7729,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1288,(R Z5639 u48 48),Z1288,Z1288⟩,⟨(R Z2130 u106 106),(R Z6552 u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z7343,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,Z4466,Z349,Z349⟩,⟨(R u76 Z1423 76),Z5830,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2353,(R Z6680 u108 108),Z2353,Z2353⟩,⟨(R u63 Z3235 63),Z7453,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5095 u78 78) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6831,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7667 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u18 Z972 18),(R Z5291 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1899,Z6320,Z1899,Z1899⟩,⟨Z2865,(R Z7116 u118 118),Z2865,Z2865⟩,⟨Z3663,(R Z7754 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1317,(R Z5725 u106 106),Z1317,Z1317⟩,⟨Z2148,Z6587,Z2148,Z2148⟩,⟨Z3112,(R Z7370 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z429,(R Z4678 u48 48),Z429,Z429⟩,⟨Z1482,(R Z5846 u106 106),Z1482,Z1482⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6711 u118 118),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u127 Z3259 127),(R Z7482 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5159 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6853,Z2647,Z2647⟩,⟨Z3505,(R Z7690 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5481 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1926,Z6411,Z1926,Z1926⟩,⟨(R u49 Z2932 49),Z7133,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3706,(R (R Z7780 u104 104) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,(R Z4146 u78 78),Z194,Z194⟩,⟨Z1343,(R Z5747 u48 48),Z1343,Z1343⟩,⟨Z2231,Z6619,Z2231,Z2231⟩,⟨(R u127 Z3162 127),Z7396,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4815,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u22 Z1505 22),(R Z5863 u48 48),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2509 49),(R Z6772 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7589,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5179 u48 48) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),Z6167,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2706 49),(R Z6879 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7712 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u88 Z1161 88),Z5540,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1978,Z6455,Z1978,Z1978⟩,⟨Z2984,(R Z7163 u108 108),Z2984,Z2984⟩,⟨Z3745,(R (R Z7823 u104 104) u108 108),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7829 u104 104),(R u1 Z4 1)⟩,⟨(R u88 Z1216 88),(R Z5559 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2024 u104 104),(R Z6476 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2990,Z7171,Z2990,Z2990⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4186 u78 78),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1370,(R Z5792 u48 48),Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z6627,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,Z7422,Z3175,Z3175⟩⟩,⟨⟨(R Z536 u12 12),Z4821,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1510,(R Z5871 u48 48),Z1510,Z1510⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6780,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3300 127),Z7602,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5189 u48 48) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z6248,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),Z7057,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3587,(R Z7717 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R (R Z7848 u108 108) u118 118),(R u65 Z30 65)⟩,⟨Z1265,(R Z5582 u48 48),Z1265,Z1265⟩,⟨Z2086,(R Z6527 u118 118),Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R Z7330 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1399,(R (R Z5819 u48 48) u106 106),Z1399,Z1399⟩,⟨Z2329,Z6659,Z2329,Z2329⟩,⟨Z3215,Z7440,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z608 76),(R Z4890 u48 48),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1548 u86 86),Z5999,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2543 49),Z6817,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z7642,Z3395,Z3395⟩⟩,⟨⟨Z922,(R Z5266 u84 84),Z922,Z922⟩,⟨(R (R u100 Z1868 100) u108 108),Z6291,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2837 127),Z7096,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,(R Z7736 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u18 Z1296 18),(R Z5683 u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2137,(R Z6562 u118 118),Z2137,Z2137⟩,⟨Z3087,(R Z7351 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R Z378 u24 24),Z4502,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u76 Z1432 76),Z5835,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2366,Z6691,Z2366,Z2366⟩,⟨(R u63 Z3247 63),Z7465,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z5113 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1629,Z6111,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6836,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7676 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z980,(R (R Z5299 u48 48) u84 84),Z980,Z980⟩,⟨Z1907,(R Z6332 u108 108),Z1907,Z1907⟩,⟨(R Z2883 u24 24),(R Z7121 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3689,(R Z7760 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z147,Z3883,Z147,Z147⟩,⟨Z1326,Z5731,Z1326,Z1326⟩,⟨Z2153,(R Z6596 u118 118),Z2153,Z2153⟩,⟨(R Z3121 u108 108),(R (R Z7381 u104 104) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4714 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R Z5851 u106 106),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6737,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7567,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5168 u48 48) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),(R (R Z6864 u104 104) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3531,Z7696,Z3531,Z3531⟩⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z5495 u48 48),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1935,(R Z6423 u104 104),Z1935,Z1935⟩,⟨(R u113 Z2952 113),Z7144,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3726,Z7795,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R Z7833 u108 108),(R u1 Z9 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5563,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2033,(R Z6487 u118 118),Z2033,Z2033⟩,⟨Z2998,Z7296,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z237 65),(R Z4210 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1377,(R Z5797 u106 106),Z1377,Z1377⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R Z6635 u104 104) u108 108),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3195,Z7426,Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4825,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u22 Z1514 22),Z5939,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2528 113),Z6784,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7615 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5224 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1799 100),Z6260,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u22 Z2757 22),(R Z7063 u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3594,Z7722,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1274,(R Z5601 u106 106),Z1274,Z1274⟩,⟨Z2105,Z6539,Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R Z7336 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4406 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1407,Z5823,Z1407,Z1407⟩,⟨Z2340,(R Z6667 u118 118),Z2340,Z2340⟩,⟨(R Z3224 u118 118),Z7445,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4899 u48 48),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1552 u78 78) u86 86),Z6008,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u49 Z2547 49),Z6821,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3408,(R Z7650 u118 118),Z3408,Z3408⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5281 u48 48) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1886,Z6310,Z1886,Z1886⟩,⟨(R u127 Z2847 127),Z7104,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,(R Z7746 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1302 18),(R Z5694 u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2141,Z6571,Z2141,Z2141⟩,⟨Z3094,Z7356,Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4542,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1442 u84 84),(R (R Z5839 u48 48) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2370 u48 48),Z6697,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3251 127),(R Z7470 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z5134 u48 48) u78 78),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1645,Z6123,Z1645,Z1645⟩,⟨(R u113 Z2623 113),(R Z6841 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z7681 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z990,(R (R Z5308 u48 48) u84 84),Z990,Z990⟩,⟨Z1918,Z6340,Z1918,Z1918⟩,⟨(R u88 Z2903 88),Z7125,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3694,Z7765,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4034 u48 48),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1335 u82 82),(R Z5735 u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2189,(R Z6604 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7388 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4757 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,Z5856,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6743 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z7577,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5172 u78 78) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1734 u36 36),Z6155,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6868 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3539,Z7701,Z3539,Z3539⟩⟩,⟨⟨Z1129,Z5515,Z1129,Z1129⟩,⟨(R Z1949 u6 6),Z6436,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u113 Z2958 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3733,(R Z7802 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R Z7840 u118 118),(R u65 Z20 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5568 u48 48) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6495,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3009,(R Z7300 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u70 Z286 70),(R Z4242 u84 84),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1389,(R Z5803 u48 48),Z1389,Z1389⟩,⟨Z2295,(R Z6643 u104 104),Z2295,Z2295⟩,⟨Z3199,Z7430,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),(R Z4876 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1518 22),Z5960,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2533 113),(R Z6788 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R Z7626 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5230 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z6275 u108 108),Z1817,Z1817⟩,⟨(R u22 Z2769 22),Z7070,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3615,(R Z7726 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1285,(R Z5633 u106 106),Z1285,Z1285⟩,⟨Z2122,Z6547,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7340,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4454 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1417 u12 12),Z5827,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2345,(R Z6675 u108 108),Z2345,Z2345⟩,⟨(R Z3228 u118 118),Z7450,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5066 u78 78) u84 84) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6016,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6827 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3420,(R Z7658 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z966 u84 84),(R Z5286 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z6316,Z1894,Z1894⟩,⟨Z2855,Z7108,Z2855,Z2855⟩,⟨Z3649,(R Z7751 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1306 18),(R Z5718 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2145,Z6580,Z2145,Z2145⟩,⟨Z3106,(R Z7363 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z415 1),(R Z4636 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,(R (R Z5843 u48 48) u106 106),Z1479,Z1479⟩,⟨Z2388,(R Z6704 u118 118),Z2388,Z2388⟩,⟨(R u127 Z3255 127),(R Z7479 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5147 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),Z6131,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),Z6847,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z7686,Z3496,Z3496⟩⟩,⟨⟨Z1063,(R Z5427 u48 48),Z1063,Z1063⟩,⟨Z1923,Z6404,Z1923,Z1923⟩,⟨(R u49 Z2917 49),(R Z7130 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3701,(R Z7769 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4134 u78 78),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1339 u82 82),(R Z5739 u48 48),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2215,(R Z6612 u108 108),Z2215,Z2215⟩,⟨(R u127 Z3152 127),Z7392,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4775 u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u22 Z1502 22),Z5860,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2503 u108 108),Z6767,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3292 127),Z7585,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5176 u78 78) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1750 100),(R Z6163 u118 118),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2690 100),(R (R Z6876 u108 108) u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3559,(R Z7707 u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u88 Z1156 88),Z5530,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u70 Z1968 70),Z6446,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2977,Z7160,Z2977,Z2977⟩,⟨Z3739,(R (R Z7818 u104 104) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R (R Z7844 u108 108) u118 118),(R u65 Z24 65)⟩,⟨(R Z1257 u17 17),(R Z5573 u48 48),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6512,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z3015 u106 106),(R Z7305 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),Z4318,(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨Z1394,(R Z5811 u48 48),Z1394,Z1394⟩,⟨Z2319,(R Z6651 u104 104),Z2319,Z2319⟩,⟨Z3203,Z7435,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4885 u48 48) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1530,Z5988,Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6792,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7636 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R (R Z5243 u48 48) u84 84),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R u100 Z1860 100),Z6284,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),(R Z7077 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R Z7730 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1290 18),(R Z5643 u48 48),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2131 u106 106),Z6555,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,Z7344,Z3068,Z3068⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨Z1424,Z5831,Z1424,Z1424⟩,⟨Z2354,(R (R Z6683 u108 108) u118 118),Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R Z7454 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5103 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6027,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6832 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3454,(R (R Z7668 u104 104) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z5292 u84 84) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1900,(R Z6322 u104 104),Z1900,Z1900⟩,⟨Z2871,Z7117,Z2871,Z2871⟩,⟨Z3665,Z7755,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1318,Z5726,Z1318,Z1318⟩,⟨Z2149,Z6588,Z2149,Z2149⟩,⟨Z3115,(R Z7375 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z434 65),(R Z4680 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1483,(R (R Z5847 u48 48) u106 106),Z1483,Z1483⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6712 u118 118),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u127 Z3260 127),Z7483,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5161 u48 48) u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6139,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z6854 u118 118),Z2665,Z2665⟩,⟨Z3506,Z7691,Z3506,Z3506⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5488 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1927,Z6412,Z1927,Z1927⟩,⟨(R u113 Z2940 113),Z7134,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3718,(R Z7787 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4158 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R Z5748 u48 48),Z1356,Z1356⟩,⟨Z2235,Z6620,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z7397 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4817,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1506,(R Z5864 u48 48),Z1506,Z1506⟩,⟨(R u49 Z2511 49),(R Z6774 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z7590 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5180 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z6168,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6881 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R (R Z7713 u104 104) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u88 Z1162 88),Z5541,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2003,Z6456,Z2003,Z2003⟩,⟨Z2986,(R Z7164 u108 108),Z2986,Z2986⟩,⟨Z3746,(R (R Z7824 u104 104) u108 108),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7830 u104 104) u118 118),(R u1 Z5 1)⟩,⟨(R u88 Z1217 88),Z5560,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2025 u104 104),Z6479,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2991,(R Z7172 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4194 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1371,Z5794,Z1371,Z1371⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨Z3177,Z7423,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4822 u48 48),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u22 Z1511 22),Z5883,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2525 113),Z6781,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3316,Z7604,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5218 u48 48) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z6251,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),Z7058,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7718 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z7849 u118 118),(R u65 Z31 65)⟩,⟨Z1267,(R Z5583 u48 48),Z1267,Z1267⟩,⟨Z2095,Z6532,Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z7331,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4362,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R Z5820 u106 106),Z1401,Z1401⟩,⟨Z2330,Z6660,Z2330,Z2330⟩,⟨Z3216,Z7441,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z612 76),Z4892,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1549 u78 78),(R Z6002 u104 104),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u49 Z2544 49),Z6818,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z7645 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z926,(R Z5267 u84 84),Z926,Z926⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6292,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2840 127),Z7097,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R Z7741 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1297 18),(R Z5688 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2138,(R Z6563 u118 118),Z2138,Z2138⟩,⟨Z3091,Z7352,Z3091,Z3091⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4510,(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1433,Z5836,Z1433,Z1433⟩,⟨Z2367,Z6692,Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7466 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,(R Z5114 u78 78),Z690,Z690⟩,⟨(R Z1630 u24 24),Z6112,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2619,(R Z6837 u118 118),Z2619,Z2619⟩,⟨Z3465,Z7677,Z3465,Z3465⟩⟩,⟨⟨(R u18 Z984 18),(R Z5300 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1911,Z6335,Z1911,Z1911⟩,⟨(R Z2884 u24 24),Z7122,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3690,(R (R Z7761 u108 108) u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1327,(R Z5732 u106 106),Z1327,Z1327⟩,⟨Z2154,Z6599,Z2154,Z2154⟩,⟨(R Z3122 u108 108),(R Z7382 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4718 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R Z5853 u48 48),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6738,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7571 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5169 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6865 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3533,(R Z7698 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u22 Z1085 22),(R Z5499 u48 48),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1936,(R Z6424 u104 104),Z1936,Z1936⟩,⟨(R u113 Z2953 113),Z7151,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3727,(R (R Z7798 u104 104) u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R (R Z7835 u108 108) u118 118),(R u1 Z12 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5564,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2034,(R Z6488 u118 118),Z2034,Z2034⟩,⟨Z3002,Z7297,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4218 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R (R Z5798 u48 48) u106 106),Z1381,Z1381⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6636 u104 104) u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3196,(R Z7427 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),(R Z4852 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1515 22),(R Z5947 u118 118),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2529 113),Z6785,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7616 u104 104) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5226 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1800 100),Z6264,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u22 Z2766 22),(R Z7066 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3595,(R Z7723 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3829,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1280,Z5606,Z1280,Z1280⟩,⟨Z2107,Z6540,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7337,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4422,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,(R Z5824 u48 48),Z1409,Z1409⟩,⟨Z2342,(R Z6668 u118 118),Z2342,Z2342⟩,⟨(R Z3225 u118 118),(R Z7446 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4900 u48 48),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6011 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6822 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3412,Z7651,Z3412,Z3412⟩⟩,⟨⟨Z961,(R Z5282 u84 84),Z961,Z961⟩,⟨Z1887,Z6311,Z1887,Z1887⟩,⟨(R u127 Z2849 127),(R Z7105 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R Z7748 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1303 18),(R Z5703 u48 48),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2142,Z6572,Z2142,Z2142⟩,⟨Z3096,(R Z7357 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4550,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1447,(R Z5840 u106 106),Z1447,Z1447⟩,⟨Z2376,Z6699,Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R Z7471 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z5137 u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u88 Z1646 88),Z6124,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2624 113),Z6842,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z7682,Z3491,Z3491⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z5309 u48 48) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1919,(R Z6343 u118 118),Z1919,Z1919⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7126 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3696,(R Z7766 u118 118),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4046,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1336 u82 82),(R Z5736 u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2191,Z6607,Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7389 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R (R Z4761 u78 78) u106 106),Z455,Z455⟩,⟨Z1499,(R Z5857 u48 48),Z1499,Z1499⟩,⟨Z2496,(R Z6746 u118 118),Z2496,Z2496⟩,⟨(R u63 Z3271 63),Z7578,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5173 u78 78) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u36 36),Z6156,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2684,(R Z6872 u118 118),Z2684,Z2684⟩,⟨Z3540,Z7702,Z3540,Z3540⟩⟩,⟨⟨(R Z1150 u24 24),(R Z5517 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1955,Z6440,Z1955,Z1955⟩,⟨Z2961,(R Z7157 u104 104),Z2961,Z2961⟩,⟨Z3735,(R Z7808 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7841,(R u65 Z21 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5569 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6496,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R Z3012 u106 106),(R Z7302 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),(R Z4246 u84 84),(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1390,Z5805,Z1390,Z1390⟩,⟨Z2300,(R Z6644 u104 104),Z2300,Z2300⟩,⟨Z3200,Z7431,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R Z4879 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z5968,Z1519,Z1519⟩,⟨(R u113 Z2534 113),Z6789,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5231 u48 48) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1847 100),(R Z6276 u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u22 Z2773 22),Z7071,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3616,Z7727,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3842,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1286,(R (R Z5634 u48 48) u106 106),Z1286,Z1286⟩,⟨Z2125,Z6548,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7341 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4458,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1418 u12 12),(R Z5828 u48 48),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2347,(R Z6676 u108 108),Z2347,Z2347⟩,⟨(R Z3229 u118 118),(R Z7451 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5069 u48 48) u78 78) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6020,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6829,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3425,Z7664,Z3425,Z3425⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5288 u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1896,Z6318,Z1896,Z1896⟩,⟨Z2859,(R Z7111 u104 104),Z2859,Z2859⟩,⟨Z3651,(R (R Z7752 u104 104) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1308 18),Z5719,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2146,(R Z6583 u108 108),Z2146,Z2146⟩,⟨Z3108,Z7367,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z421 1),(R Z4654 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1480,(R Z5844 u106 106),Z1480,Z1480⟩,⟨(R (R Z2396 u78 78) u106 106),Z6707,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u127 Z3257 127),(R Z7480 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5157 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1655,Z6132,Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z6848,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7687 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1064,Z5429,Z1064,Z1064⟩,⟨Z1924,Z6407,Z1924,Z1924⟩,⟨(R u49 Z2920 49),Z7131,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,(R (R Z7777 u104 104) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4138 u78 78),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1340 u82 82),Z5740,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2229,Z6615,Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z7393 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4776 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1503,Z5861,Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6768,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),(R Z7586 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5177 u78 78) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1751 100),(R Z6164 u118 118),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2695 u84 84),(R Z6877 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3560,Z7709,Z3560,Z3560⟩⟩,⟨⟨(R u88 Z1158 88),(R Z5535 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6448,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2978,(R Z7161 u118 118),Z2978,Z2978⟩,⟨Z3741,(R Z7820 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7845 u108 108),(R u65 Z25 65)⟩,⟨(R Z1259 u17 17),(R Z5577 u48 48),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6516 u108 108),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z3016 u106 106),Z7306,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z4322,(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨Z1395,(R Z5813 u48 48),Z1395,Z1395⟩,⟨Z2326,(R Z6652 u104 104),Z2326,Z2326⟩,⟨Z3209,Z7436,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z602 76),(R Z4886 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1533,Z5991,Z1533,Z1533⟩,⟨(R u113 Z2540 113),Z6807,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7638 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R Z5245 u84 84),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z6286 u118 118),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7080 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,Z7731,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3849,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1291,(R Z5656 u106 106),Z1291,Z1291⟩,⟨(R Z2133 u106 106),Z6556,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R Z7346 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4482,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u76 Z1426 76),(R Z5832 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2355,(R (R Z6684 u108 108) u118 118),Z2355,Z2355⟩,⟨(R u63 Z3239 63),Z7458,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5104 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z6028,Z1606,Z1606⟩,⟨Z2594,Z6833,Z2594,Z2594⟩,⟨Z3455,(R Z7670 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u18 Z974 18),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1901,(R Z6323 u104 104),Z1901,Z1901⟩,⟨Z2873,Z7118,Z2873,Z2873⟩,⟨Z3670,(R Z7757 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1320,Z5727,Z1320,Z1320⟩,⟨Z2150,Z6591,Z2150,Z2150⟩,⟨(R Z3118 u108 108),(R Z7377 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4694 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R (R Z5848 u48 48) u106 106),Z1490,Z1490⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z7484 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5165 u78 78) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6856 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3512,(R Z7692 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5489 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,Z6416,Z1929,Z1929⟩,⟨(R u113 Z2943 113),(R Z7135 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,(R (R Z7789 u108 108) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),(R (R Z4174 u48 48) u78 78),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1364,(R Z5749 u48 48),Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R Z6622 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z7411,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4818,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1507,(R Z5865 u48 48),Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6775,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R Z7592 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5183 u48 48) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),Z6234,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6883 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R Z7714 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u88 Z1165 88),Z5551,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2015,Z6460,Z2015,Z2015⟩,⟨Z2987,(R (R Z7165 u108 108) u118 118),Z2987,Z2987⟩,⟨Z3747,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3769,(R Z7831 u104 104),(R u1 Z7 1)⟩,⟨(R u88 Z1218 88),Z5561,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2027 u104 104),Z6480,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,Z7294,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R Z4202 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,Z5795,Z1375,Z1375⟩,⟨Z2245,(R Z6631 u104 104),Z2245,Z2245⟩,⟨Z3188,Z7424,Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4823,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1512,Z5911,Z1512,Z1512⟩,⟨(R u113 Z2526 113),Z6782,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z7611,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R Z5222 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1797 100),Z6255,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),(R Z7061 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7850,(R u65 Z34 65)⟩,⟨Z1268,Z5584,Z1268,Z1268⟩,⟨Z2096,Z6535,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z7333,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4366,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,(R Z5821 u106 106),Z1403,Z1403⟩,⟨Z2331,Z6663,Z2331,Z2331⟩,⟨Z3219,(R Z7442 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4893,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z6003 u104 104),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6819,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3399,Z7646,Z3399,Z3399⟩⟩,⟨⟨(R Z938 u17 17),(R Z5277 u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6300,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2841 127),(R Z7100 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R Z7743 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1298,(R (R Z5689 u48 48) u106 106),Z1298,Z1298⟩,⟨Z2139,Z6567,Z2139,Z2139⟩,⟨Z3092,Z7354,Z3092,Z3092⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4522,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u76 Z1436 76),Z5837,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2368,(R Z6695 u118 118),Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R Z7468 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z5127 u78 78),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1631 u24 24),Z6119,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6838,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z7679 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u18 Z985 18),(R (R Z5303 u48 48) u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1912,Z6336,Z1912,Z1912⟩,⟨(R Z2885 u24 24),(R Z7123 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3691,(R Z7762 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3990,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1330,(R Z5733 u106 106),Z1330,Z1330⟩,⟨Z2155,Z6600,Z2155,Z2155⟩,⟨(R Z3123 u108 108),(R Z7386 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4726,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,Z5854,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6741 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7573 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5170 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z6151 u108 108),Z1712,Z1712⟩,⟨Z2678,(R Z6866 u104 104),Z2678,Z2678⟩,⟨Z3536,Z7699,Z3536,Z3536⟩⟩,⟨⟨(R u22 (R u18 Z1094 18) 22),Z5510,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1938,Z6428,Z1938,Z1938⟩,⟨(R u113 Z2955 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3729,(R Z7799 u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3787,(R Z7836 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5566 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,Z6491,Z2040,Z2040⟩,⟨Z3004,Z7298,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z239 65),(R Z4234 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z5799 u106 106),Z1382,Z1382⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z6639 u104 104),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3197,Z7428,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R Z4855 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,Z5951,Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6786 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7617 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5228 u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1801 100),(R Z6268 u104 104),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2767,Z7067,Z2767,Z2767⟩,⟨Z3613,(R Z7724 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1282,Z5626,Z1282,Z1282⟩,⟨Z2108,(R Z6543 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z7338 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,Z5825,Z1412,Z1412⟩,⟨Z2343,Z6671,Z2343,Z2343⟩,⟨Z3226,(R Z7448 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5059 u78 78) u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6012 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6824 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7653 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z964 u84 84),(R Z5284 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1892,Z6312,Z1892,Z1892⟩,⟨(R u127 Z2850 127),Z7106,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3645,(R (R Z7749 u104 104) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,(R Z5704 u48 48),Z1304,Z1304⟩,⟨Z2143,(R Z6575 u104 104),Z2143,Z2143⟩,⟨Z3099,(R Z7360 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z406,(R Z4606 u48 48),Z406,Z406⟩,⟨Z1471,(R Z5841 u106 106),Z1471,Z1471⟩,⟨Z2377,Z6700,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5141 u78 78) u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u88 Z1647 88),Z6127,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),(R Z6843 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7683 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1023,(R Z5311 u84 84),Z1023,Z1023⟩,⟨Z1920,Z6347,Z1920,Z1920⟩,⟨Z2912,Z7127,Z2912,Z2912⟩,⟨Z3697,Z7767,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4122 u78 78) u84 84),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1337,(R Z5737 u106 106),Z1337,Z1337⟩,⟨Z2210,Z6608,Z2210,Z2210⟩,⟨(R u63 Z3140 63),(R (R Z7390 u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R (R Z4764 u48 48) u78 78),Z459,Z459⟩,⟨Z1500,(R Z5858 u48 48),Z1500,Z1500⟩,⟨(R (R Z2501 u104 104) u108 108),Z6747,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),(R Z7581 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5174 u48 48) u78 78) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z6159,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2685 100),Z6873,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3553,(R Z7703 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z1153 u24 24),Z5521,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u70 Z1957 70),(R Z6443 u118 118),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2965,(R Z7158 u108 108),Z2965,Z2965⟩,⟨Z3737,(R (R Z7810 u108 108) u118 118),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7842 u118 118),(R u65 Z22 65)⟩,⟨Z1235,(R Z5570 u106 106),Z1235,Z1235⟩,⟨(R Z2053 u36 36),Z6500,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3013,Z7303,Z3013,Z3013⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4250 u84 84),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1392,Z5806,Z1392,Z1392⟩,⟨Z2317,(R (R Z6646 u104 104) u118 118),Z2317,Z2317⟩,⟨Z3201,(R Z7432 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z593 76),(R Z4883 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u22 Z1520 22),Z5980,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2536 113),Z6790,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1848 100),Z6280,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2774,Z7072,Z2774,Z2774⟩,⟨Z3617,(R Z7728 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3843,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1287,Z5638,Z1287,Z1287⟩,⟨Z2128,(R Z6551 u108 108),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7342,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4462,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1421,Z5829,Z1421,Z1421⟩,⟨Z2348,(R Z6679 u108 108),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7452,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5072 u78 78) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6022 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6830,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R Z7665 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z969,(R Z5290 u84 84),Z969,Z969⟩,⟨Z1897,Z6319,Z1897,Z1897⟩,⟨Z2862,(R Z7113 u108 108),Z2862,Z2862⟩,⟨Z3661,(R Z7753 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,(R Z5721 u48 48),Z1315,Z1315⟩,⟨Z2147,(R Z6584 u108 108),Z2147,Z2147⟩,⟨Z3110,(R Z7368 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4658 u48 48) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,(R Z5845 u106 106),Z1481,Z1481⟩,⟨(R (R Z2397 u78 78) u106 106),Z6708,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3258 127),(R (R Z7481 u108 108) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5158 u78 78) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6135,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6849 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z7689,Z3500,Z3500⟩⟩,⟨⟨Z1065,(R Z5457 u106 106),Z1065,Z1065⟩,⟨Z1925,Z6408,Z1925,Z1925⟩,⟨(R u49 Z2921 49),(R Z7132 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3704,(R Z7779 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4142 u78 78),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1341,(R Z5743 u48 48),Z1341,Z1341⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7395 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4780 u48 48) u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1504,Z5862,Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),Z6770,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3294 127),Z7587,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5178 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1754 100),Z6166,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2700,Z6878,Z2700,Z2700⟩,⟨Z3561,(R Z7710 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u88 Z1159 88),(R Z5538 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1977,Z6452,Z1977,Z1977⟩,⟨Z2981,Z7162,Z2981,Z2981⟩,⟨Z3742,(R (R Z7821 u104 104) u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R (R Z7846 u108 108) u118 118),(R u65 Z28 65)⟩,⟨(R Z1260 u17 17),Z5579,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2083,Z6519,Z2083,Z2083⟩,⟨(R Z3017 u106 106),Z7321,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),(R Z4342 u106 106),(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨Z1396,(R Z5817 u106 106),Z1396,Z1396⟩,⟨Z2327,(R Z6655 u108 108),Z2327,Z2327⟩,⟨Z3210,(R Z7437 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z603 76),(R Z4887 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1539,Z5992,Z1539,Z1539⟩,⟨Z2541,(R Z6811 u104 104),Z2541,Z2541⟩,⟨Z3365,Z7640,Z3365,Z3365⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z5254 u48 48) u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6287 u118 118),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z7081,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,(R Z7732 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3854,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1292,(R Z5659 u48 48),Z1292,Z1292⟩,⟨(R Z2134 u106 106),Z6559,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,(R Z7348 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4486 u106 106),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1427,(R Z5833 u48 48),Z1427,Z1427⟩,⟨Z2357,(R Z6687 u108 108),Z2357,Z2357⟩,⟨(R u63 Z3242 63),(R Z7459 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5108 u78 78) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z6107,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6834 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R (R Z7671 u104 104) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z978,(R (R Z5296 u84 84) u106 106),Z978,Z978⟩,⟨Z1905,Z6327,Z1905,Z1905⟩,⟨(R Z2881 u24 24),Z7119,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3677,Z7758,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1321,(R Z5728 u48 48),Z1321,Z1321⟩,⟨Z2151,Z6592,Z2151,Z2151⟩,⟨Z3119,(R (R Z7378 u104 104) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z440 65),(R Z4696 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,(R (R Z5849 u48 48) u106 106),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),(R Z7486 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5166 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6143 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),Z6860,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3528,Z7694,Z3528,Z3528⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z5490 u48 48) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1930,Z6419,Z1930,Z1930⟩,⟨(R u113 Z2946 113),Z7136,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3722,(R Z7790 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4178 u78 78),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1366,(R Z5789 u106 106),Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R Z6623 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),Z7413,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4819 u106 106),Z512,Z512⟩,⟨(R u22 Z1508 22),(R Z5869 u48 48),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2515 49),Z6776,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),Z7596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5187 u48 48) u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),Z6236,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z7053,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3581,(R Z7715 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z1171,(R Z5555 u48 48),Z1171,Z1171⟩,⟨Z2016,Z6472,Z2016,Z2016⟩,⟨Z2988,(R Z7166 u108 108),Z2988,Z2988⟩,⟨Z3756,(R (R Z7826 u104 104) u108 108),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30408 ok30408)
