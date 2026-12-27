import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 108859436630086) (lf 57349)) (node (lf 1351717) (lf 12482723864) (lf 1351717) (lf 1351717)) (node (lf 130306960629963) (lf 927843783054721082) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943787) (lf 738671710534139924) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 860285396368900132) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582389300) (lf 93469494558756) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784716) (lf 12080144436) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953542169) (lf 117653516058664) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555817037) (lf 129755190755432) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105000063196) (lf 11141021734) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 8043618171440365453450) (lf 981896882039767116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 16107044928) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 120955406614536) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 557116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335431) (lf 3375457) (lf 14093811794) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1008905279020367896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 1008923970718318656) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 801722104512135188) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033385995) (lf 107212852920344) (lf 5033385995) (lf 5033385995)) (node (lf 1089970077883973778) (lf 927827290380304412) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 66526963769431) (lf 11409285162) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122665) (lf 945846087204765732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 15033720928) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 1008923970718318632) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 81372987424776) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 111062083518506) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 1080983768276009050) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486430125394151096454) (lf 138552156323916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 115456506216508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 990910673062690904) (lf 4630683653)) (node (lf 57728185999369) (lf 963880277192015896) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771729391762) (lf 8265105227498765598796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194343) (lf 9932668948) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 136352529055768) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 9298239962830412316700) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 778300) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200232120) (lf 990882085760368676) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 98966046916740) (lf 98966985687092) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738222026781) (lf 123156980039726) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232406172) (lf 97865662087176) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050865) (lf 1062947375842623538) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 810727101253877776) (lf 1319063) (lf 1319063)) (node (lf 14497161414) (lf 136354475212896) (lf 14497161414) (lf 14497161414)) (node (lf 16040911015) (lf 828739301813977100) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 945866977925742660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 918820090991149084) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852466245) (lf 990896930509520904) (lf 7852466245) (lf 7852466245)) (node (lf 140753663541484) (lf 129752305074196) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 918820095555379332) (lf 1080971123422527516) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424767508531) (lf 900818886352863272) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439179) (lf 13556768842) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 909818389160493094) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 1135009371618508858) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516151) (lf 16643981366) (lf 516151) (lf 516151)) (node (lf 123709890961569) (lf 891787497708224520) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 111063023042616) (lf 3211529) (lf 3211529))) (node (node (lf 6509830169) (lf 1008892084880637976) (lf 6509830169) (lf 6509830169)) (node (lf 8043708269824413548682) (lf 1116991671687970868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751456828358694338600) (lf 111060070252556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 990910671452045380) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3391829) (lf 13556842570) (lf 90119)) (node (lf 88255274414891845003001860) (lf 13825064984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129757137707210) (lf 9298077849736501100602) (lf 129757137707210) (lf 129757137707210)) (node (lf 1941613) (lf 7748380189865518874644) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 107212047581200) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284424723) (lf 810733699129049116) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 891817740586237988) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 828752495416639524) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956873) (lf 13087752250) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119897) (lf 136347495432232) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369947) (lf 6124949611188743929864) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 1062940779310055462) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 1135019269370642508) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 113263120072776) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 8117513223126915891208) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 6979878972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490145) (lf 14764802140) (lf 1597579)) (node (lf 126455515504802) (lf 131948911968280) (lf 126455515504802) (lf 126455515504802)) (node (lf 1071978770998050958) (lf 7600977402648716738632) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368016167116) (lf 7748461254658811691028) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476770955) (lf 107214866432024) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286643) (lf 7527172387765978988572) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882073) (lf 891817741525762098) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 1062939679261229092) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1080987063388209192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 666607519426314248) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105473) (lf 945849388021465130) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084564) (lf 1080987066810892384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964805) (lf 136353267253326) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 666609718449569804) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 120953259130940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380318601250) (lf 963882476215304216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5973368901) (lf 9150666047623862812768) (lf 5973368901) (lf 5973368901)) (node (lf 16040943791) (lf 81370840334356) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 13087506460) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299813) (lf 12482723880) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159866687688) (lf 557119) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255332411) (lf 765703200144965670) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691192343) (lf 112163272884278) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 112162266251316) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 7748461248061741924360) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 12348522552) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 109960827043856) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 828739305035202572) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473719) (lf 111058459639876) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 1116978477548240924) (lf 11745452175) (lf 11745452175)) (node (lf 6241689621) (lf 860277698176778252) (lf 6241689621) (lf 6241689621)) (node (lf 8255332403) (lf 945837292588253204) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 548904) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 1080962874132037672) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 14966997074) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 91267250225190) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 123158389325888) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 112162668904506) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564941984) (lf 972852292208853000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 12348883000) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 4295295000) (lf 10805813393) (lf 10805813393)) (node (lf 1679437) (lf 8043699249423435006004) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 120955675049996) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 1062970465587003460) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 8117513259410799607882) (lf 77978150488493595035746308)) (node (lf 125356406513826) (lf 16107044888) (lf 125356406513826) (lf 125356406513826)) (node (lf 1062970472097464460) (lf 963880277192015936) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788193594314408036) (lf 7453250299084138692628) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 109960827576452) (lf 107212047826960) (lf 109960827576452) (lf 109960827576452)) (node (lf 92484965266054652776169490) (lf 9297969746852769595420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 990896932388569124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 8707691955289546227748) (lf 16712130775) (lf 16712130775))) (node (node (lf 720655664502898824) (lf 13423370312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 1008916274136809512) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321741) (lf 76974940848136) (lf 6510321741) (lf 6510321741)) (node (lf 2105595) (lf 909820588183814186) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 1080977173353726030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 131954818023496) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925283) (lf 990866691792273416) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 108858631045180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3195235) (lf 950376) (lf 872488965)) (node (lf 22542605918217) (lf 112155286831128) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 9150503904843137646664) (lf 6107619411) (lf 6107619411)) (node (lf 1135037413930598604) (lf 81368424349716) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476885643) (lf 112163272884248) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 9150485866255372320796) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901705) (lf 105015306780722) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 118758262374436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3556974613) (lf 16913031292) (lf 3556974613) (lf 3556974613)) (node (lf 138001260109979) (lf 1135043453861691432) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890863261) (lf 8117306057544056471560) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067521) (lf 828760191998033970) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 131955757547606) (lf 48933166964745) (lf 48933166964745)) (node (lf 15839568036) (lf 738667311682322444) (lf 15839568036) (lf 15839568036)) (node (lf 3408175) (lf 13288128580) (lf 3408175) (lf 3408175)))) (node (node (node (lf 738671712145571973) (lf 3441009) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 129204361715851) (lf 1008923970718318616) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852499027) (lf 860285394489851912) (lf 7852499027) (lf 7852499027)) (node (lf 8855513644349823500462) (lf 111060607123476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787525) (lf 900827138327379996) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 13825065000) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007624) (lf 12818645060) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599003) (lf 97867675353126) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 131954482479158) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 138550545711156) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 828737106011947016) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 101162854875192) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 136349106503696) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 1116991671687888948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 9395798028) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 852036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 10469425180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 105012756545548) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 8707854076080038838292) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 112163272884264) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136309) (lf 123151745204264) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407790235) (lf 1564776) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 91266444984358) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 138549404860480) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 136351925076026) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 74774575874056) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 945857083797553208) (lf 3440913) (lf 3440913))) (node (node (lf 303139) (lf 117653515862040) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 113254932676662) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960491) (lf 7969939272735994298380) (lf 7449960491) (lf 7449960491)) (node (lf 3293509) (lf 129750157590596) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 111058459885642) (lf 1335429)) (node (lf 1368103) (lf 95661806960664) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 1117004865827602496) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314358860) (lf 801722101559345172) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 2885787659) (lf 981891930814890000) (lf 2885787659) (lf 2885787659)) (node (lf 102816485367955) (lf 8264979100320919928860) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973401673) (lf 12819152934) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 990882084149493796) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 16644513972) (lf 1008918473160097832) (lf 16644513972) (lf 16644513972)) (node (lf 53332555702301) (lf 8707493781512778776584) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 990885382684442666) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1117010368419266646) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007083520135) (lf 117661435084876) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 1062924286635638792) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 852028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 990907373722501202) (lf 1409392645)) (node (lf 57727112241161) (lf 131948912050200) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 9298122893429356281928) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 990873288056471572) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 119859854393368) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 105015709335608) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754200477912) (lf 11006804004) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 99516339626117) (lf 981891932828155950) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 11677466670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197264028) (lf 8117315064743311228936) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657969249) (lf 97864319991858) (lf 8657969249) (lf 8657969249))) (node (node (lf 516123) (lf 918813493921251344) (lf 516123) (lf 516123)) (node (lf 57729259970569) (lf 131956025983066) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 765688907030675468) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 108858631045188) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (node (lf 1053944578863022218) (lf 10469310492) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852417045) (lf 891817738707189768) (lf 7852417045) (lf 7852417045)) (node (lf 1657395039200723052) (lf 115458653700116) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7526974222789667537028) (lf 981891931620196380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101167217918100) (lf 16107044904) (lf 101167217918100) (lf 101167217918100)) (node (lf 67626072694811) (lf 13288333382) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250203) (lf 7969822193439333613606) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 918841538850160698) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900736126696718364) (lf 13690830902) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 106390194929471084095537184) (lf 972852292208787464) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 990893079265837112) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 837755296490422296) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 9297996781644673400884) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 76972793823244) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277117) (lf 990907372917112900) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 16107552912) (lf 113260167282716) (lf 16107552912) (lf 16107552912)) (node (lf 119311441748167) (lf 891817739512496148) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131123) (lf 91270471270436) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892968591) (lf 138549404860456) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 918836583665713192) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 950335) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 118758396592166) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111123) (lf 1080973874818842696) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 13825065024) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 111059801817096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 990893080876646456) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 138546786926616) (lf 1351843) (lf 1351843)) (node (lf 51132458639373) (lf 1008916274136809526) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 990868890815528972) (lf 16846266603) (lf 16846266603)) (node (lf 3424585) (lf 129755660517446) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 115462277578826) (lf 90117)) (node (lf 10773132748219717271556) (lf 524312) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121509793849485) (lf 1008908577555349562) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 6789149498030877360148) (lf 16846250187) (lf 16846250187))) (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 32439284441139) (lf 136349911810076) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415255) (lf 860288694903832612) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 801730897652367396) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 1335350) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 119852807749672) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057755) (lf 129750157590591) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468831452) (lf 945847188998209574) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1286173) (lf 1008918479804039244) (lf 1286173) (lf 1286173)) (node (lf 5167980613) (lf 16643981376) (lf 5167980613) (lf 5167980613)) (node (lf 1876131) (lf 9127657480) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 115454224400444) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597575) (lf 3408225) (lf 14496366680) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1116991671687872536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532684431) (lf 1135030259721961536) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 828743699323617300) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5033517067) (lf 1335320) (lf 5033517067) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 1008892084880932892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348761) (lf 105014769811498) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122617) (lf 972867685371641892) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 67624059232307) (lf 1117010363385823272) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890977997) (lf 7748299118475156291592) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958111) (lf 11409358890) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 1080983770423492698) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 117661569302606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 7748299120674179547148) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 990910671452045372) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 120954064535644) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 1008916274136809496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1089990970752647314) (lf 9150548943038434689100) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194319) (lf 945837291111743508) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797112474236461066) (lf 138551552344088) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325255864357) (lf 11677319208) (lf 64325255864357) (lf 64325255864357)) (node (lf 136903762043081) (lf 12818645052) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 1062939679261524004) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 98966985769012) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 136351119769646) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 828737102253850632) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 129754318340146) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 918813493921382416) (lf 1319055) (lf 1319055)) (node (lf 118760746303624) (lf 138553498501216) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781959) (lf 101164465455116) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 972888576092618820) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 981870486713860124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973254165) (lf 105012488110088) (lf 5973254165) (lf 5973254165)) (node (lf 1990771) (lf 9933062164) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 927840484519739432) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139091) (lf 111063493050442) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 11140562982) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84628054252200188107210760) (lf 1135014320964337722) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 16912449590) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 909801896486141960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 115461069619256) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 327704) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 8043681235024925491252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487591464) (lf 909804097522712588) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473729) (lf 118754235842628) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 129755928952906) (lf 155655)) (node (lf 10773348927598900822020) (lf 14362001432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120960038027404) (lf 9298167921729048674362) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129722712141) (lf 747678909788897300) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 900799099506311300) (lf 878287698908119056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225878470707) (lf 7379508363183486566428) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571270) (lf 909832139095752740) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 101166076067876) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 1335360) (lf 9731940489) (lf 9731940489)) (node (lf 35737953443865) (lf 138546787123240) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241869853) (lf 630578718649188360) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 101166478721066) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 117661166649416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 945830695518486536) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7785185340) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3514795) (lf 129757136912476) (lf 1335443)) (node (lf 1035923583015338118) (lf 136347495350296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 7896125307828606435400) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135039063399416036) (lf 8117396136133673811988) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 13086752792) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 7896107269240841109532) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288969) (lf 12819251250) (lf 6510288969) (lf 6510288969)) (node (lf 66527500640313) (lf 90167738662948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1117015860944044072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733389981) (lf 738665109706276872) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 990885384295252010) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084556) (lf 1080987068958376032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259987013) (lf 138552290541646) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 6125057699778824273932) (lf 7852564517) (lf 7852564517)) (node (lf 3260715) (lf 120954064437308) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 1008918473160097816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852466259) (lf 108864469721158) (lf 7852466259) (lf 7852466259)) (node (lf 16040911055) (lf 1062930883168206868) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 107212853133340) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299797) (lf 524328) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354476007638) (lf 1564740) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255135803) (lf 765703200681836582) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 113262784528438) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 123157382692916) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 7969822176946659196936) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 945857082320977976) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 112159850332176) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 95661807026222) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 9395732492) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 14093533252) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 1134992876326158364) (lf 16040452267) (lf 16040452267)) (node (lf 7852498965) (lf 860288693293219852) (lf 7852498965) (lf 7852498965)) (node (lf 7718199347) (lf 945837293393559572) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 1597480) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558581) (lf 1135006070465789992) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139035) (lf 14497079384) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 909818389160558630) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 131952334995520) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 113262180548666) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564909216) (lf 990866690986770440) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 129754720993336) (lf 3293453) (lf 3293453))) (node (node (lf 15100813469) (lf 109955994943512) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688581) (lf 8265060178308352278580) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255283307) (lf 9396092940) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 120954064437316) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 972888577971781706) (lf 1106053)) (node (lf 125355399856260) (lf 16643981336) (lf 125355399856260) (lf 125355399856260)) (node (lf 129757137707148) (lf 1008916274136809536) (lf 129757137707148) (lf 129757137707148)) (node (lf 13429734148749317144652) (lf 93468420816916) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1138699) (lf 878304191582781456) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 837755296490635292) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 105014367158308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 90164517371940) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 94300641436780481776877608) (lf 1080973869248479272) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8389402717) (lf 7969624018563054534664) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 11409063978) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 1135020368882270286) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 136352864600136) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 990866692597579784) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 14093533244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 15838642284) (lf 1409359877)) (node (lf 57727112241189) (lf 113254932676632) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839151123) (lf 9298077857433082495048) (lf 5839151123) (lf 5839151123)) (node (lf 1135039063399366860) (lf 9932603412) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624369291) (lf 113262784528408) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 8043699236229295472668) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973286937) (lf 105015709040696) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 120957285662756) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3557007381) (lf 107214061092910) (lf 3557007381) (lf 3557007381)) (node (lf 138001260044443) (lf 98967723868206) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 8707601867903835865096) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 101167015591986) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 1135039058432458864) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 136353804124246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 747674508521160716) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 945864778902454340) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 1117010363385823256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241804309) (lf 860288693024784392) (lf 6241804309) (lf 6241804309)) (node (lf 1974385) (lf 8117477200926966628372) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 918841536836894748) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517816152213) (lf 14362001448) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 129755190755396) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 828753594928267302) (lf 16980598971) (lf 16980598971))) (node (node (lf 117657878806662) (lf 136352529055798) (lf 117657878806662) (lf 117657878806662)) (node (lf 11658630518499585720348) (lf 12482723894) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843297) (lf 74771354583048) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 12348588088) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 138548129792016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 7379535397975390371892) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642341) (lf 945832893065232396) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 15838576708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 16174669969) (lf 10469507100) (lf 16174669969) (lf 16174669969)) (node (lf 103366625961301253300994070) (lf 860277698713649172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315699) (lf 990873289667346452) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 113260637044776) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 131948911968296) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 852063) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 1062940778772856870) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 918844288233209928) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 108860778528776) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 945857084602859576) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 123151745089560) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 131948912050230) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266859) (lf 8117513225325939146764) (lf 8255266859) (lf 8255266859)) (node (lf 3342661) (lf 7748542346939895201862) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1062960570519355466) (lf 1597573)) (node (lf 30239724216359) (lf 98959670804504) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 1135019264605519936) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091627) (lf 801722102096216084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 1008913528579162128) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 8855274910680699322396) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901719) (lf 860288695306485802) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 90166933291044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 2031801) (lf 1080976068271767592) (lf 2031801) (lf 2031801)) (node (lf 68725987057693) (lf 6789068426640514777096) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 93465468239914) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 123158993305676) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 6789068428839538032652) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 15838576700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 990907374527807570) (lf 2483134469)) (node (lf 31338833158153) (lf 136347495432216) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361344659) (lf 8855446071655795523656) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584210991) (lf 81370840268820) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143965709) (lf 123156241842200) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 8265123215508996046876) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769369) (lf 105015709433912) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477880) (lf 8117513238520078680100) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 810733704834072708) (lf 1008913530592428078) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 109962840309806) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135030266232520860) (lf 8707610875103090622472) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 909824986230325298) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 1008885487810838544) (lf 188431) (lf 188431)) (node (lf 57730333745161) (lf 136354072559706) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 93467883945996) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 1062958370958917700) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 810733698323644444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241853509) (lf 909832137216704520) (lf 6241853509) (lf 6241853509)) (node (lf 1657395039200723048) (lf 118757188632596) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918813498284261508) (lf 1008895937198424092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517749035156) (lf 16643981352) (lf 99517749035156) (lf 99517749035156)) (node (lf 104576584825608357357961290) (lf 945864786217418822) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 8707691956389057855526) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 927848738104918074) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 14362001462) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695200) (lf 990866690986704904) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 101162854940728) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 85766202163224) (lf 6509830173) (lf 6509830173)) (node (lf 129207314784459) (lf 900818886352961588) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 1062926485121695756) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 115455700910148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 16107552912) (lf 117658213859356) (lf 16107552912) (lf 16107552912)) (node (lf 135804250415315) (lf 9932890132) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389599349) (lf 8117315080136474017828) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 138551552344104) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 109955995140136) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1564788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946156) (lf 120957419880486) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627467) (lf 1117002671837872200) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 14362001472) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8707773004689676255240) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 1062950674377801784) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 11677319192) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 1117005965339246646) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 738671707312914452) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 13288505414) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 118760812511306) (lf 155653)) (node (lf 10773348927599102173218) (lf 13422362648) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 130305886871693) (lf 1080966172667019322) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 747678906030800916) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (node (lf 63225610018867) (lf 138548935098396) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 105014366797860) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 97867541135396) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971768328) (lf 1597494) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638497305) (lf 123151745286184) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555816989) (lf 5460866824533992112136) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 990883184466690086) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569883) (lf 1080976073842098252) (lf 51131384569883) (lf 51131384569883)) (node (lf 97926681079912863791333380) (lf 16912449600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 129751499767816) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 118753161936956) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3440993) (lf 129756868477016) (lf 1204363)) (node (lf 127005338427527) (lf 4295409688) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978770998051014) (lf 1117024657037197376) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091597) (lf 828743699860488212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 1597464) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 1080949679992602652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882121) (lf 860288695843356722) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 990882084149559332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 1135024762163740712) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103322218715) (lf 8117233999950018412552) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 129753781469226) (lf 1958079) (lf 1958079))) (node (node (lf 720662262378037388) (lf 1135026963804553306) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 123159127523406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 666609717644263436) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 118754235842620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 1062970466124005468) (lf 9463472261)) (node (lf 1400875) (lf 1117002666804314136) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 8265123241897275113548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194287) (lf 972858889278619668) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797112474035109892) (lf 107212853018652) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 12080021544) (lf 64325255864341) (lf 64325255864341)) (node (lf 136904298930377) (lf 108864469516356) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615707) (lf 90167738957860) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966516703364) (lf 1080962877555081268) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064504349) (lf 12080037940) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 828737102790721544) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 11946328114) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 102264245534736) (lf 1564833) (lf 1564833)) (node (lf 13490503816) (lf 136355548954736) (lf 13490503816) (lf 13490503816)) (node (lf 16577781927) (lf 7748461250260765179916) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 111057654333508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1008892084880736284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852466197) (lf 1062954524547579912) (lf 7852466197) (lf 7852466197)) (node (lf 7852679251) (lf 7969939277134040809492) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 981883680853491752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 14094426194) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558077) (lf 972868784883204134) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 84628054252200188107194376) (lf 119857706909760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 12482773050) (lf 1564859) (lf 1564859)) (node (lf 1013431976714764448) (lf 9127362568) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 118759604551736) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 98959536488472) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 8265042163909842763828) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807751488355205353373736) (lf 115458116829196) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506497) (lf 118755041148996) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 13556940874) (lf 155659)) (node (lf 125906229436549) (lf 14630469656) (lf 125906229436549) (lf 125906229436549)) (node (lf 129756131049612) (lf 9298239979323086733370) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727060930637) (lf 6567806583544469602324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 109960357789828) (lf 10939924496) (lf 109960357789828) (lf 109960357789828)) (node (lf 63225610002451) (lf 8264952078723155656732) (lf 63225610002451) (lf 63225610002451)) (node (lf 8191327264458147414166) (lf 12819136548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 7969822192339821985828) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715085) (lf 1597504) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023593) (lf 918844280247222312) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 630578719186059272) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 909820588183748650) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 981897981551394894) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 119860189937736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 945830696323792904) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 13288128572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3539297) (lf 14764900444) (lf 1597587)) (node (lf 126455045701766) (lf 102258876825624) (lf 126455045701766) (lf 126455045701766)) (node (lf 8781650092016033906830) (lf 8265060189303468556360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 828743702276407316) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476787339) (lf 109964249595928) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967257) (lf 11946156082) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950812216) (lf 108862657576996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1677893651) (lf 16912769148) (lf 1677893651) (lf 1677893651)) (node (lf 102816351084699) (lf 1135030259721961512) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 738665110243147784) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 93466273841194) (lf 8658067569) (lf 8658067569))) (node (node (lf 990878240020267148) (lf 1117015865977405536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 119861129461846) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 738667309266403340) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 7785480252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 1117004865827602456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5973368853) (lf 860277697908342792) (lf 5973368853) (lf 5973368853)) (node (lf 16040911023) (lf 81371645640724) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 837759151358033948) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 13422362664) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 778308) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599027) (lf 93469628776486) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 119859854393398) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 131953475846196) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 8117396129536604045320) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 990893079265771576) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 123154966773776) (lf 1826971) (lf 1826971)) (node (lf 58829174317131) (lf 7527172397661583638574) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454243881) (lf 891789696731480076) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 14496235588) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 95667980976156) (lf 11745419407) (lf 11745419407)) (node (lf 7852302357) (lf 105012756250636) (lf 7852302357) (lf 7852302357)) (node (lf 16577880275) (lf 972858891157831700) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 13086670888) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813353) (lf 4295409704) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 14496292952) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 11140628518) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 131954482479168) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 123157785346106) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 74773770567688) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 12348981304) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 112155286634520) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 8265123228703135580212) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 129751768203276) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 129749620686916) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 990902975675990090) (lf 1138821)) (node (lf 1026919682161262724) (lf 16912449560) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 1080973869248479296) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 765693307493105684) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1006739467) (lf 918841536031588368) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 837755296893321244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 1062954526426628132) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 11006345252) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422740499) (lf 13691805772) (lf 3422740499) (lf 3422740499)) (node (lf 1515700) (lf 1117002666804314152) (lf 1515700) (lf 1515700)) (node (lf 6510321693) (lf 8117197971152999383048) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 945849385739649066) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 1008923977362178134) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 1062924286098735112) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 14496235580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 8117540285406610391122) (lf 2483101701)) (node (lf 31338833174537) (lf 117653516058648) (lf 31338833174537) (lf 31338833174537)) (node (lf 7718264915) (lf 8265105225299742343240) (lf 7718264915) (lf 7718264915)) (node (lf 1957999) (lf 945837291111677972) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 117658683621400) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299827) (lf 8265060165114212745244) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901657) (lf 909832140437930040) (lf 8120901657) (lf 8120901657)) (node (lf 136905775325369) (lf 11006705700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83417800140907063963435012) (lf 918841538044854318) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855786745484361882) (lf 11677384750) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053652125) (lf 747672308961034248) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 828760195756130354) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 57730333745221) (lf 138552827412566) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 91268860657676) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 972886377069330500) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 1053944579064422562) (lf 1117015860944044056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852417093) (lf 105012487749640) (lf 7852417093) (lf 7852417093)) (node (lf 62129856946281) (lf 909808495569223700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093893) (lf 927848736091652124) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 14630469672) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398278219) (lf 12818743364) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 101166210285606) (lf 16846315739) (lf 16846315739))) (node (node (lf 13745439023113) (lf 138551552344118) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658900736126696767540) (lf 524342) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 12987084341976450695256) (lf 891787497708158984) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 945857082321043512) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 7527172381168909221904) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 8264979113515059462196) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 972854491232108556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178813) (lf 950340) (lf 3178813) (lf 3178813)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 1425552) (lf 109961632350236) (lf 1425552) (lf 1425552)) (node (lf 103367511432038939215151126) (lf 765693306889125908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 81371645935636) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 119857706909736) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 136347495350312) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 15839256684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 91267250290726) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698127515) (lf 963880284506996808) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 13422362688) (lf 565315) (lf 565315)) (node (lf 843843) (lf 7969885227341442498568) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 972878681561825336) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 131948911853592) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 136347495432246) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 945832895347048460) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 118760544075846) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 120960372670546) (lf 1138823)) (node (lf 30239724199943) (lf 98960341893144) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644899552838074382) (lf 1117005965339246656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 7453286327881157722132) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885804043) (lf 1080971122617221136) (lf 2885804043) (lf 2885804043)) (node (lf 837768498751226002) (lf 9297996768450533867548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401625) (lf 105014769516586) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393785) (lf 90167738597412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161191059) (lf 14631067738) (lf 14161191059) (lf 14161191059)) (node (lf 16644513972) (lf 1117004865827602472) (lf 16644513972) (lf 16644513972)) (node (lf 8389369933) (lf 666607515668217864) (lf 8389369933) (lf 8389369933)) (node (lf 2056383) (lf 1062942977796112426) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 1008926174237950042) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 131955086458956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852597349) (lf 666609715228344332) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 950332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 115456506396754) (lf 4630618117)) (node (lf 57728185999397) (lf 138546787123224) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970954113218) (lf 9150593976835685220424) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7449731119) (lf 81371645575188) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 123158389325848) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286629) (lf 9298167905236374257692) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426767385) (lf 12818350140) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708208312) (lf 945846089486581796) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 112161863598126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9298167940976811278492) (lf 765686708007419912) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8657838145) (lf 11945934898) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 85771570872336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101460469257547055112) (lf 138553095848026) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6912794663) (lf 97865930522636) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 108859436351556) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 837755296490520604) (lf 1433647) (lf 1433647)) (node (lf 7852499033) (lf 12818907144) (lf 7852499033) (lf 7852499033)) (node (lf 16175194349) (lf 120956211920916) (lf 16175194349) (lf 16175194349))) (node (node (lf 918820095555379338) (lf 1008913529384468508) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101167217803412) (lf 16912449576) (lf 101167217803412) (lf 101167217803412)) (node (lf 104576584825608357357961242) (lf 108864469794886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 828753598686363686) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 1008913531397734458) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 532543) (lf 15033172022) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 74773770502152) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3383707) (lf 108863999754296) (lf 3383707) (lf 3383707))) (node (node (lf 2214797329) (lf 900805692213133336) (lf 2214797329) (lf 2214797329)) (node (lf 120410282221707) (lf 1008905279020466228) (lf 120410282221707) (lf 120410282221707)) (node (lf 108807751488355205487820840) (lf 76973599129612) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 1062964968028782660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16107552912) (lf 119857237147676) (lf 16107552912) (lf 16107552912)) (node (lf 119311441748119) (lf 14966489108) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 8707610890496253411364) (lf 8121131109) (lf 8121131109))) (node (node (lf 9346855575561) (lf 11678277678) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 112155286831144) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 950367) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 11140923430) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111115) (lf 927853686511222860) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 14630469696) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 115457848393736) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 101162855235640) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 12080021528) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 1117024657037197366) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 90169885884436) (lf 15906726059) (lf 15906726059)) (node (lf 3490125) (lf 972886378143219782) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 120959835799626) (lf 286725)) (node (lf 10773348921001831055364) (lf 13690830872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960629901) (lf 8043681238323460374586) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 747678906567671828) (lf 15772246187) (lf 15772246187))) (node (node (lf 79174032212100) (lf 117660831105059) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878454323) (lf 6862999529118679597084) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 105014366863396) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 801730901410463780) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 12483584058) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119913) (lf 131948912050216) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869901) (lf 6051162634893771505672) (lf 6241869901) (lf 6241869901)) (node (lf 1056887) (lf 1062940778773151782) (lf 1056887) (lf 1056887))) (node (node (lf 33537319477261) (lf 1117004870861127756) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 9127755784) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 120952453627964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3473761) (lf 14496464984) (lf 1335435)) (node (lf 95668720124038) (lf 113254932594712) (lf 95668720124038) (lf 95668720124038)) (node (lf 999912930287337614) (lf 1135039055815114816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127590605) (lf 101165002326036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403029131) (lf 13086670872) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 1134992876326354972) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 105015306387506) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 90166933356580) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232299) (lf 1008926169741606952) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 8707529810309797806088) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 11409457194) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 1135026965952036954) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 131955220676686) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8707529812508821061644) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 118755041148988) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3260781) (lf 129750157590632) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 1135017065582231576) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241853523) (lf 9150593984532266614870) (lf 6241853523) (lf 6241853523)) (node (lf 16040943823) (lf 990873288056537108) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474236461060) (lf 10940022812) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538661720085) (lf 442408) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 111063492804676) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615675) (lf 1062939679798427684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 13086752822) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 12080119860) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 101159633649720) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 9664200720) (lf 1269911) (lf 1269911)) (node (lf 14497161352) (lf 138554572243056) (lf 14497161352) (lf 14497161352)) (node (lf 15503777959) (lf 8117396131735627300876) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 1062960569982206020) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 1080949679992406044) (lf 11745452199) (lf 11745452199)) (node (lf 7852499013) (lf 105012488208392) (lf 7852499013) (lf 7852499013)) (node (lf 7852679219) (lf 8117513229723985657876) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1335336) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 1008905279020367912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 14093639762) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 91266444918822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 123156241842240) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 109963645616186) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191840) (lf 945830694041976840) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 120958627840056) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 3624206360) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 8855337974269622157364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 118756651761676) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 120953259130948) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 7969939306820854759498) (lf 548875)) (node (lf 98967120789636) (lf 15033171992) (lf 98967120789636) (lf 98967120789636)) (node (lf 1062970472097464460) (lf 918844280247222336) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630630988) (lf 765693305077186580) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109960827576454) (lf 878297594512916496) (lf 109960827576454) (lf 109960827576454)) (node (lf 63225878437907) (lf 8855247889082935050268) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571222) (lf 945860936114782244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 8117396144929766834212) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 13423108168) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023577) (lf 963880277192015912) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 7453115184498247565320) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 891806189405896746) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 1008919579315667022) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 123158724870216) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 972852293282758664) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 972886377069330492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 15838576744) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 109955995140120) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 8855355999663247949896) (lf 1728595) (lf 1728595)) (node (lf 1135039063399416012) (lf 828743703081713684) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13624270987) (lf 112161125400600) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 8855337961075482624028) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288921) (lf 1062954527366152242) (lf 6510288921) (lf 6510288921)) (node (lf 113643491687329514818043960) (lf 111061680865316) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946361877) (lf 16912449603) (lf 1946361877) (lf 1946361877)) (node (lf 138001260109995) (lf 1135039055815114792) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218701) (lf 90169080578056) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067553) (lf 1062942978333311018) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489035404) (lf 1135030264486920288) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57730333745223) (lf 123159664394326) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 90169349013516) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 909835981346619460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649227) (lf 1117005965339246616) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241804357) (lf 860280996443275272) (lf 6241804357) (lf 6241804357)) (node (lf 16040714415) (lf 108861583835156) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 89620667170844) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740197) (lf 13690830888) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570696) (lf 1826884) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599019) (lf 801731997163995174) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 123158389325878) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 136351522422836) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 828737105206640648) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 101162049568824) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 131951059927056) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 98960341909556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 909804095509397516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277113) (lf 14764703812) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 98966515908636) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711205908) (lf 9396019212) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577880243) (lf 990873288862040084) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 112161125400616) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813337) (lf 113254932594728) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 14764728412) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 945847186716393510) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 136352529055808) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 131953878499386) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 1062924286098440200) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 8117513249515194957880) (lf 3375377) (lf 3375377))) (node (node (lf 123156108116112) (lf 113254932480024) (lf 123156108116112) (lf 123156108116112)) (node (lf 42336231399437) (lf 918836583665713206) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 9396191244) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7785480260) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 990902976481296458) (lf 1204357)) (node (lf 1026919682161262724) (lf 95661135872024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 61028197556295) (lf 1117002666804314176) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590604) (lf 6789203541226405904404) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1812045835) (lf 927848735286345744) (lf 1812045835) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 7527109337371195686940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288983) (lf 105014367256612) (lf 6510288983) (lf 6510288983)) (node (lf 1117028513516142806) (lf 972867685371576356) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 16644513972) (lf 1135017065582231592) (lf 16644513972) (lf 16644513972)) (node (lf 68725987057741) (lf 630578721601978376) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 972870983906525226) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 113263388508236) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 74774576168968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 14764703804) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 972892976018292818) (lf 4630585349)) (node (lf 57728185999399) (lf 123151745286168) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757748243) (lf 9150548940839411433544) (lf 63227757748243) (lf 63227757748243)) (node (lf 7584211051) (lf 972858889278554132) (lf 7584211051) (lf 7584211051))) (node (node (lf 7453250302387237781643) (lf 117660831105048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 9298077833243826683932) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 12819300408) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956054201) (lf 129753378816036) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339626131) (lf 963877534318641198) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 102266258800686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135030266232520908) (lf 91268592222216) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658034753) (lf 11945869362) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 9663873040) (lf 221207) (lf 221207)) (node (lf 48933166948361) (lf 123159932829786) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 747674510937079820) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 990900775847247940) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 1053937981793255562) (lf 1117024657037197336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5570600981) (lf 105012487815176) (lf 5570600981) (lf 5570600981)) (node (lf 13577380161132323242088) (lf 8707773011286746021908) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 981874339434151964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101167217918116) (lf 15033172008) (lf 101167217918116) (lf 101167217918116)) (node (lf 67626072694859) (lf 13289119814) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 7748461264554416341030) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 102265520652346) (lf 18143619751945) (lf 18143619751945)) (node (lf 11658900734477227950108) (lf 13422362678) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12986944728738600517664) (lf 9127297032) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326211) (lf 972878680487919672) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 10469212184) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 8855274923874838855732) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 990868890010025996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244349) (lf 972892974139195460) (lf 3244349) (lf 3244349)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 1966254) (lf 112160655638556) (lf 1966254) (lf 1966254)) (node (lf 103367511432038939215052822) (lf 105013293121556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1126035163082014898) (lf 747687702123823140) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892706439) (lf 131952334995496) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 900822184887795752) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 15838576735) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 111061815083046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 1008916280780783688) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 13690830912) (lf 581699) (lf 581699)) (node (lf 942187) (lf 891787500795248648) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 990893080071340088) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 136347495235608) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 918844280247222326) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 972854493111320588) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 13288407110) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 129756465823826) (lf 1204359)) (node (lf 56628540203047) (lf 900818886352863256) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 1135020364117164096) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639757) (lf 97866467393556) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033287691) (lf 1135014318145765392) (lf 5033287691) (lf 5033287691)) (node (lf 1089973376486105250) (lf 918820090991345692) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 53332287348809) (lf 891817740988891178) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295513) (lf 11006410788) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 14631329882) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1135019264605519912) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 666607516205088776) (lf 6241755165) (lf 6241755165)) (node (lf 2023663) (lf 93466273546282) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 1008926176385433690) (lf 121506840682645) (lf 121506840682645)) (node (lf 7896134315035445444742) (lf 136353133035596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258181) (lf 7453151215494289850380) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 990907372917112892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 1062964968565866578) (lf 2483200005)) (node (lf 57727112224777) (lf 918844280247222296) (lf 57727112224777) (lf 57727112224777)) (node (lf 981902380672499858) (lf 9298167929425630068808) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194347) (lf 909808493555908628) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 131954482479128) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524332597) (lf 9150666010240467468316) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709622509769) (lf 108864469516348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315055288) (lf 990882084955062308) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 98966516703378) (lf 1135014320159031342) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222026805) (lf 117659421818926) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763637916) (lf 93467615510536) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050873) (lf 972875381953036338) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 9664004112) (lf 1319067) (lf 1319067)) (node (lf 119310502125705) (lf 131956428636256) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 828739301277106188) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 13556596804) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 900805692213231644) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241853461) (lf 945860934235734024) (lf 6241853461) (lf 6241853461)) (node (lf 17248952557) (lf 9932963860) (lf 17248952557) (lf 17248952557))) (node (node (lf 918820095354028164) (lf 1080953531236483100) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 98960341893160) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 108864469893190) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 91264028999718) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 1080971125435793466) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516155) (lf 16107044918) (lf 516155) (lf 516155)) (node (lf 141302345474265) (lf 74774575808520) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178761) (lf 7969885253729721565240) (lf 3178761) (lf 3178761))) (node (node (lf 4362346521) (lf 963856087935844376) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478226456770) (lf 1080962874132135988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 108807456308923179341512744) (lf 108861046964236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 115456506216516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1966224) (lf 123155772080156) (lf 1966224) (lf 1966224)) (node (lf 135804250415303) (lf 860280998322323492) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 7453250307880231714852) (lf 8121131061) (lf 8121131061))) (node (node (lf 1224988445433233416) (lf 12080930868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953542185) (lf 113254932676648) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321755) (lf 1826932) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606910172) (lf 129753513033766) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 15033172032) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 118756383326216) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 108856349327420) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 442392) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153092) (lf 918836583665762362) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943819) (lf 7748371182666264117268) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 990900776652734534) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p29141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c1d2513783fe1b4c36682a481e703d4079802ea26b006c2c08212a267150c39e85589ccb3994225846508c2390a897c341225d3996732845908aa3912732ce6508da3f5a898c6d10a5a1bf2220c381088138268988e0908da3bba898c45908aa381a897c51517e944b60fc8049220a15ec109512b83b20d040b48192a25311647ec512788da11647ed512582fa03ac0e951238e6a151c8908431102e206443d88751042203487381b308e92fd60f38bf4a24305b4365843109b9447e36983368abb150c2ae4641896a12b424d8a508c7f190431f8596a23b2094432c86710c9446e2a181db0a2a15624f3d119223627a417b89e6a2370c3c17e8aeca2330c4417d830d1449345688c8d15031a063c6824d159a4a062468a51199a3a342c0c58d5aa22f018488ac047010d11367268fe5089a3f7a781ce731fd6115c81d44418cea1102515ca3b14552dc65b88a829c17382c78184571de9444e71e8fa108ae3e2a220c12708812fd62a1873d0ab242c41784b7197060d045b84af58096024219cc36506711eb63ed87ac947728ec18582f515e928ee58482f917e928ae51589f705e628ea888c11d0885443e00d8023010d44368819104a217011c09e9109803e021a883c2a5005e093c0bd833aa20b018411651038b8a1704393429583ee0a52880cbb308622eea87fc381023a110287ec6d3067143ee1c08440a1f316bc109483f907e1d8e40f8762a0d7011c04647afa0d61eba87bc0e504c943d60f4853521e10cee1b2833aa1e70d94369833aa1e305cc0d54ffd8c0e02d412c4a1b813217bc05e8a1b17a13ed62cf85e0848f07d404c824697c31934324859697a307d404c824c8ad71d242b54bcf979e3f8c1d98fb4979f0ee41d68ffc944712f461a4a1d8952128c2538c3c9437419c3b342eb85d6286c50e8bcf061e2f4250ec2f505fa2f8250dc2eb1446286c17b8a1ca1df07d4051824c8fe3207c3f8477b903e1dea107c04d041d1df63ed877c9b2736246c984551ad543b62c285870dbd0c262e38308a1d704cc0c950e98e3a1c6c1128270a1cf12b42ac44298a9603c421450e58e620db2871c5430e72156a870c5a3006a422a86fc5a30dd2185a86ec5a70bde07d404c908f0496436e8338790a1b3038439f8726a1af028c12547b990de1ee210ac1f905aa013c10a50d581e20442754cea90b463aaa868d0d11fa6434e2d49032a1a3168c2d28fd485cb0d8417247618ec21fb2856c35d2159433e01b8384a19b3f341fd8de6a19702ac1f050c982ea05c41f050c78a9e18cc017816f03a543163ee878790f61eba367c1c503a204420c8c5430ab6064441188750f0d038636786cd0b2d037606e801501c108ae0fd822aa18702ac1f1430983f60c2285dd0c11fa642ec7df50c1a1820fbc1f68deca183402c1fd8de0a17f35946c283ed1af142f6368852d0dfd42ee1fa83ed1ba11c0e2a880f90e0542e605583e487fb0ff47e983f91bd90ff61fb83fd1ba142de77f83fb1b6940ae6f4902b07f63f3a85ac5fb0c5942ce2a181e7215a156c858c7e5105320ac41450af809a084a856c1e706e142ae0259069005d1b6e1b286db0c7e1c9a854c54d06ca1b7439341af8cea049c15041ad835a06fc0d750918af2424430b50a78b420822852c5bd00b60e32851c2312143081c84fc07f10e31e4c3b0c8710ec1427608580868d831b4c39346bd8d821c4c35e509b908a1e5284cc15f212f202c43d877ea12b08fc10346e78dce0ff430b50938e9a1faa848c84310de20ba847c1f10076082a846c0450216036a845c1f121130b2410550878bde184a842c6e90c29420e1c2861720ff1fbc422c85f10891e9683f87a4a103081c2ec86128ff71fec83fc86f0fd541f62d582cd04151de63cb884d0ef141ee0a5868702c61ac483cc785105621aa0a2c36102921a2417386b10f8a21ec430413f828a005c09f40918152035a047c0910026023a83ac54b0ad518661bf90748c2b18642b78614a0ef17b41f88616a0eb181c05a83e2a0df1b6c19b4007800e001483750738152099c12b50698232045c0e940018b7600042f0879da0d21e72381c64f08511c0638087110e0541c6035802ea0df199c14a47a18aa210a23acc7590f41417e82f87a4a0db1c3c32d887920d721ec42747f590de1fea3a6c74d0fe9000600380010b760882834c86f107539fe2f785ed1cfd419e43787a4a0cb001c00185ef049520f62f785ed1e211efe2dc838a8ea31d4441e47538ea61efa3fbc7510fed418e0fc82d5041d418630b87fb20bf21bc421479f90e21e7a82ec1f9041d050e08d81428f4f1e7c43887a6842707e4109505b90de1e7282cc7bd0f53217c3d4421783f2085a3b9c5bb0bc11d76413875b90aa1dca319c14f02a200ba317c6330afa18ba1b7c6d102ea13da184c06d04590bc61ae836e85df18ec39c854501ca07942ad8821104e1d743ad88170ee6214c26f810107ea1962175c2eb05de0c241788a2485df0bac5fa82ef14750bae18182eb060228aa82bc4af095a125c52950558382071c0d5505382e205d41f25051838607240d54e8788ce113c7b94d7587560ee41da8d74840f07c41034e83a0963a1c7418e9d05563ce2743c2bf05520af4743504f930225fe218897ea09b1c5c388817306713a0e15782c31d05412e7998e8b05623d22824c1e706d9) (ReplayFast.packedGroup 6 0x8fc7cc514ba29610621c9c393085547b66c18d2f046634da8f5c6ff0e3619828f4c23b1d65479e40c8822a3cb07ac29891bca3c710c426d419585e206548f0c7890fc9477e073810084fb194c13e51578e86455a8eec66f0d2d431e06790c6a3b705bc0b8802ea3b305240b14801903220028ebc84f0cb147560b990f2a3a745040b242ef82da1b2c177484b8eda212a8e8c6930e4d473e1e591cd8c7a10628e5c66f0e4d472631e8262842f013c10b51c78bc247163a88792a3871f948e0c8290ab9463e1a7918ea297452c08051bf8e5e156a0d7c1af067146f63a48568a37717f412a51b987063efa8dbc2f1236b1bcc8d9c85d0fbd46c64078476a2cf079c8b35159a2b219628d7c55d2282058a8b9c73b22e546b63a1852f22b546ae3cd87f2a3531b2c1e584dea34f0db48d2d15502c5468e074841aa343076428d9166a33f1b7427d519d825e057a8cdc68b2333053423b5197809603628b9d173232b457432c519382da137a8c8c14b02c5463e39882f0a31b16bc108518b82ea13e28c4c0790205461e22c8fcaa30b171c1d15183839204428c0c23f1b0945fe847917da136185a8bdc3d50e0545e60f585310ad145de0bf86dd09f145d60978192a2e707648b8c73b05e145be2938568a2db1914330516b8eea1f928abc53322ad45a639e82f0a2cf1cf41789165a162156a8b1c8530cb5458605580dea2bf0bc48aec7e710b1456e0f68568a2b345342ae515783d615a28aac7850fc9454e21884dca2a318e432d514f8ab645364148856a2971ffc3b751498c7a09923bbc1030eee196a892c6c509b9448e1f78e9ea2431564379910d90ba208a883c3cb09b543de0f590748f5b1eb43c750e7882610341ea853aa1cb017402f81d2a1af06f441c47778eee2162867c643085542ce00e8086a14f190c33050a3871e1242845c0e70205420e024905ca0fb049c33a82a2a0f707fc883507386ea420a177c50105dd41263439122a05707ec886419183b60642515c03521452216254907a889b399422648838e6a439a0a2c2fd02891b9e2d186e691030d7485943fd87fa40aa43fc54d224921ee2a2912090eb0d8c87b487393ce28aa437c35d21c9219e1ba90ce90bf17d486b47bf86ee1efa42ac03f20f920ae2d5908a903f07c4853481d83fa41ca148c1f70521080e0f8820286e30d741b8426386c6098a124c1f5049109360fa824c849707d4125455b8a86156a1c6c37707190b9e1b082e6844707cc111422183e60882132c36304c90f461bc83d0841307c4104420583e20812105c1f104150a5e0fb8296852707dc14947e986ba41221b6c35d06d90dae1ae836a86d30d741b4438586ea0e121c5c3770715137e2a284de8833152420c44db8a8a136a3c5c7e90f151f9e3f487e68f9b1fa43e647b78fd21eda3bbc7e90eed06f641581bc8f1320ac3c447fd90561ff2403c82b100d1f6e415881c8eeb20ac3ba478590561e12008c7db00211e6e3ed879a8edb1f6c3b647658fb61d923e1c7db0f851d5640f87548ed7207c3b5485390aa214a402c85510091ece42a87b28f4721543d1480f90ce203a3fcc8670ff1217643a8872903321d440c480990ea20223e9c8750fa520d643d88348eaf21ec3ab481790f6205a405c87b10151ffe43d87fe8fa321ec3e847c590f61f12426c84d10b91f6642687d88f9f21343e747d790be1f5a3b4c85f0ed120be437882e8e9721bc3a5470f91021c3a43ec8850e1d21e643e870e9073220c387483790fe1c3a41ac8790e1d15e641a8578906720cc2bc4831906215e2417c82f0af11e3e41c85788f1b20dc2bc41bd8f1a06f23c5c78f03791d5e3c581bc80231d5c00847558eaa00423a7c74f00211d2e3a58010a28f104c1f2508983e2168c844432986be0ca2195c35f065513762a284dc88eb151c23a44738a8e11ca23bc54708ed10762a4841c8837152420d43cf86f20f3a1e9c37907a515662a185588aab150c2aa45578a86155a89fc1fd227d44ce0f39132a23f0d9488f456b8a9615aa882c1fb220943f61b290fca1eb034c87a511187024442107c1f9041d438e0f290e2a15b1cf485650ef8bea43ba874c0f521d143261bf90c8a1970dfc86550b986fe42e2847c5a7211d430e1bf90c2a14b0ddc852506f86ca41ba1b7c52d06dd418e027906284e30d9c138421183f20842216c5510859094e0fe825284af07f412b425583fa0952279c54d09e50f9e1bf83e687c30dfc1f043df86fe0f7a213c551084d10962a8842488571544215443d870210f219ec36506790cde1b28336866b0d9419a422d83f608b2114c1fb045109660fe8258853b07fc14e42a183fe0a82222c381088910fe1c0843e844f07ec11343a386fa0e8a249c54f092512462a78490891f153c24742a583fe0a9214fc1ff053d0a8e0ff82a284b707f412d43a586fa0e921d0c37d07410e761be839c873f0df41cf43e386fe0f8a1f2c37f07c9110e1c084428917153c245448d8a9e12322b3c54b0acd13ee2a684fa89ef153427b44f58a9a13d227cc54d09f1414e1bf90528acb152c2b245638a96158a2b4c54b0ad144e61be9138a28b16bc8574ffd83fa3ff20d7c1ff035d450e0af9141904a1e064338780902720ac40947c790ce1f1a705c173034938267048e0aa27f09a40568256a27b171435d513b8c3618842cb513980da)) (q (ReplayFast.packedGroup 6 0x31fc0fb8059075616e41ba8c690fd61d341c5838d082a11c41f190fb1916323c2fa92b698d3219c64b846708aa11b46488c8f18e6110c09e84e10346322c1f78c6898e3138421e4c61862a318262dc04318b60822631c0590101318638b87210d760bac65b4c5f98ce1a9c62942a9854e0a3c62f8c8105520c5464142a98552321262fc2a718be31841558c6298cb49dc62a4c63862a32ea630c28f1961317e153828f05720b0c18a8ca498b71e4c3a8927c90670d941b38c5f044d07461b2836703a233c44198c5b18bf007c15285870451316e1b3822690674acc1b38ca719523204657822700860184628823f2296081a147c36506ce0a7c14e8587003e08aa143c287198a0a361d98bee850f4acc142c3ab07720a1a0e8d2b306ca0d9c0fb828f19a233746498d0106ea49dc63183ad03a231c41fd88670fd61fcc3cd908f050a089c114801d0b0a16cc12d882f0bde328a0e8d2b319ba0eb402c804306ce0744671822906ca0d9c2c285b3051a328c054825a83a34acc39281d106ce08a42c2842b21851d9604c80c0851f0a3c3b2883317df49dc62b4833906649dc63248339066316c9638bef0bde32525f7c83318b62fbc3358c5e98b749dc62d4c5f80864acc1b38227045249dc3df801d0b0a316462f874d07ca0eac3f584e1070a0fdc6304bef90660dd496481f710621fdc3dfd2b306ce089c114927700a600742c28c5918b60f8c1d584150f7d20ce0218375259207dc1f685ed17de0a143c6878f10661fc43cd884521020e12964d2b306ce16cc2dc822b00c231625f7c3ed00864acc10587990fe20e141d58287a4ee3162142c365050e0a145f74c95a4ee313a3b2c28f24ee3132147c1f725660d941b38765047e089c1148c8719123254029801d0b0a161c2d98375006e0ee412d8c7f0bde0a3464583e3082a1efc3a687f70fd620c4433866b2592323a146c5ef06ea07dc1b283ed01460e143f5882f0e960a3c1468bee8ecb1d949598cd68ecb1d9464652c986ce0fdc1fd8c9118d21384055844307ca007c2c2822aa29700dc1d987990fe2219c1fd83ed22951d963b28cca99eb0ac465e47658eca0ecc67a88668ecb00d42dc83b300b20d9c3f987ed0eca1d4403f827d0bbd33d601a8cf507f60fb4103914b8b720ecc02c87910f321e4c3a687630ea21efc040807f0bbe0774073865522954b1e1b283670c0e02d412d52c58af608a2961c0350572207a960d1c50bbd4afe8e087caa57b16848e3881ea5771cf4280888090e321c410341bd8a9203a40de52b98fee1d3a95bc66b105d4ad63aa8798a5670d9c958c5c700da08aa957c5fb217141de2d3820b213641da956c01d01b14aae031808ca553026c3cc876b01894a9e23c92a580c60e8a951c0a30bea0f4a950c18914e54a7e1a48b64a53b198413b4bcb8f2e21343404a1986ce2f2c17e8a18a5370d9494cc1270cea0a9294bc8450c214a563b480c0a527309417e8bf2a523213c32d528186ca0d9c940528f84aa094c2be801504254a3638b87210d754a2e13b9289a28a1982943c36506ce46ea5ecc34117b14a1604c80c495230c84544c5ef17a11da63b48794950f2a24543834315214a0e3528b4ea50302a4129527f876616e402c838ca4fb0eac2dc8fb4a4f711e487f5279823a050213ec0fb04f949de1b3927580c2089a939c63b0cb1494e2549252a4e346ac10351cb8ce6472a379c6c70de549be7138f6d059a3a2a936c74922b549ae0f6856aa39b03a48e6521f83ca039c90f855ca4d3034c0f481aaa4cf02044388208a0e3074c9229070a4cb0e1c1e2526382fe1b7427b52178e5e485a930c0eb01da00ba92fd16b06e10ca60b486c706514976280925b8796401a92cc1ed20e9477e0f291dea4af07942ae52558d160534173525382961a1c23a52518f361e3a855c0a903fa42aa91ec2fd2479493e17e81490d120b9a528c5d71ef5288e2ea8b28943b287452a8a43094a294250eca1d1446311a529cbc1171e12f45074a45895a12ac5224a4194a62902926d24d177a1414542524d8a06146c53e524b8baa2cc28a8c5d722a1294e25c8a52a35f07848d74c3783c2058a520d24b186e12ec520524b8942128c5224a53896e127c52952498d0e1ab2923c14902962d6a91ec149247905be0b781a4a48b049409081d2a48718345e45241835643c40b88258a47f011c09e523d8e6a078425d91aea4770d940b981d2872703dc3218392a47305cc19d51d980ee476291bc513095e2fd291ac64f01f210aa907c14d241d48ce06683d9081548c60a981d2a45f0a9c90d8e82a45b02a4915c5fd04ad45a60f39168a45305cc87e50eb82d6142c87551d7906a475a913c75d0201489602280d6a44701dc0b152218c72487e20c921d900a209a90cc51303c2486290dc11b0539486625792178ab2443437852158f9a21f2909c38106fe13d2908c1730351483e34582e4a41b0f5490651b1a362200a906c7110e2a13e40e487a0a417012c06b520982d61372903c03d070a0304902c76d0fe548063a887eca0a306b482881ab24020442901c1eb23794806023808323b547fe0788643071e10aa8d2d1a506e147f68348140a3f7011c872802ea3f3439404351f7a21a15628fac7810fc20dc28f5c7410c4a47aa8e9c1db095e04bc8e9911aa3e7189433051f1808e05028f7cd571d2a) (ReplayFast.packedGroup 6 0x124497ec06703a51076074863d0839069e0a081a6a5f707a407681d29cdf119c2368e6e9ac3358497d92f507663f4297dcd731ac9358697d8d731ac14bee97a8fb0a5f30eac7564ffb9ff60eac81852f78b76088297ac3b9075a3fda6b9cd83075635ca82bc115046608bc65c407d846221c403e4c478aa203c40e948b783be057a45ac8b5116e165a546c33f06822a3252ad05714aa415c24e8c46a5e7191c2cb520d8a460f549068569037e070c27c871b0f41489e072922721c5220639e8880a5e302cc27483e4a5df02a412c52ed8e7e1ae243dc49710f6479c2ab52eb83b6064a974c6670529217e405886090ab07c442a90db10bd4b9e1e284c8a5cb00941f352e38092084a970c0450216022a96fc23f04114b7600f822ca5b71fbc422860ea5b308f410452d7a0b61d7a96ac2d10236012c0a052d38152095a933c05724cd4276030804521394b460278212a403009400a813c9f6b48047da4a2b80ae28aa967c7f30eda1d922e6c5cd105d4b361dc8866a59716ec02b8239044142562d09094a593168410352c58d1220d2961c5fd04b14ade02790f8a567079c39e8371216244ca957c5af04294a6e0238061011949f608d82a2a4e717f431551c9a29a19628dbc32121dd32062d68c80a3671cd42ac911d0d6146ae0a581e109461cbc8a18558910b0c4444242a98af60aa28c2c0b50c0e0f9a8c1c01d01ad458e08d8140a29703a48e45081a1020dc2861c73921c6426e8a6865aa103458c3f15077a3661bc2830c54f0a9a340608e843e99f7012487c42178b5e085a678c063073d3396343814b0e6e0c3c1b887e10f02203c432816308ee0ecc3584ce38dba05fc19d4a2d869e0d245164cdf8e621b148db4cdd8cd21b1c14b4cdb80da461266bc5430a2619ec441911d0d59332e3a286be8d831d043604cc5a402177a65fc1bf230532ee3a3915a9963498c1f34caf8e8a1ae4655c71f0cc132a636884f2994b17f43164ca38bf60f8a64fc1f110a9326630383e4992f14dc0ba8540992b05d427d4c9189a21a442644c8f8e8613421e8c09b0bda0f421c5c5b9076601641c54c8d8b720ecc2f0474f8f3e1d3a1e8c3f507a1322e1fd838499130e741d28063078d3206021820a98ff026c2f683f520c20f4263cc20b06ae1f5c3ca4c73807600d46864c69804a037a633c4e1222106560ec819498cb0fb42f68616843f04540f9836506ce087c10e878f0e96179c049825a98c7003414b4c618fce21b23e1c2970f861e3a549c7b90fa92976549821b14b9317e39b86ad10da1f9c1b84c598e6e0dc259bcb3704362b2262ac34f16e5314e0258c51823a04f2627d05b0441312e00b802501b52fbe00e80da9067005c01280d8902317bc30b834921dd1b9e2bf858d0c610a3e94d8ccb19ca115467d4285880a4aba08ac28502290a362f786e6850b0a14678828d193208fc93b883318a10456142828d19e2168408a83e919324acc66b8cab051e0a9c10287990fe2204466583ab0709285e84d86128c6f01fc41f85de850b332c408828d19e21684142823f24e218da142c811051a33c42d08c99050a082c1588c64850b0a3467885a1022a0fa464c92b30f321fc4142838490230a340218cca8c6f0a3401a811507d218dc1c247bf8b72177a3d7c8490ed61d92146cc8d051a326231bcc99256618da3d6c6ed20ed19e610491ab070918de1d68cd6882b026404d8c9d258e331a1e6c2c30411045664c828d02290e362fa87ad21dd0d6e17e830f16a90a361b392c505190aa62c28630851b0d9c11382878026084a08ac11503a307442d0859f190d074666885ad192504566788c99082a0aa408a8c99050e1a64959836724ee08a42d98cd503a208fc63341d180860742143c69925660d9c93b8229106616cc1438cc518ae329c11f83b3238e4b0a143d2b300861ebc0e8c20918b61e4c62c875107723ed208acc99082a07c463081d105520a1c146837500861ebc10487910f321e4c3a687b90ec61fc43a887bf0772219c2368455142e2fbc7da85df0d361a8433c882f0c6e045402c8c6307160e3403f83cd01ce494c20c8805102104561748c9925660d6c625928718f2327c16885f3195232fc43e83210f9a0a5c149811505cd2fbe1b385b30451285e9598a170b72336c94d82d6942f0ee47da86a7196d1efe15484150f5e49dc9598c5918b60c6c62f47af80860dd40f8836506ce08fc113822924ee20cc964801d0b0a314412d8667189e1ebc3c8874d105e17d43df47af90563152146cc9917de32641468a1704110a363c9875119324acc66285b90f5e0a342f047af8d4e0c6c659428799324acc14387ae97df08fc5f747af993210541548c530f5e21043cd820498a708f411f92770636314a3d7c7af19a9285e01a8bee8f5f32649598cdf1932105402182a904121e443a685b918b6177c3d7845708c61ccc3298c9903a218241b38c5d0456014c1c5838d0c721a1c32c8851109e203c3c3847524a606ec0a68265142d31762bd85850c591ebe64c81d10552105462d85b9008608243cc87630f221d3430487af24ee317250cc11b05491ebe399805918c601fc1c5838d093a077431c87af18d20c3c50c4c6982964924626d07902bd1ebe93987af10e9105664392b31912324c1b39277189a089c11488330026007400f85850b0e32041b2836704b6))) (q (q (ReplayFast.packedGroup 6 0x2a725ebca3703ae2a8a328c57d0ca12a3e9ff8a8f06822f5a9ffc34b067e2a6a9fec5ff07c53ffe2ea8d911ffe0eb47f353fb814e02940e953f980ce0e82300c60104ad4fde0cb80dea7eb165422153f38026007406f53f18096037c012813ca6470bf499153ef8e5612ec28b8558a7db12bc2ab53eb8a6649b29f4c30f27d14f869f0877ea7d312d4437446f886211ba805c3cb20154f9e02f8152a6471cac0eb84b5025e19ec626486190c24f2a4a3c04d012122ae38d87150df6101c37e47cb85364c8a3e2c8ab05fa251a172c2e50f961f14414878510c2220c0af846b0d5912ae25784ab14091fe6488890f0b2d0ef68ea8ac882bb0e240a584b32346200c3c087f9101e05741de845708e54f9601083a0a7c7338c29c53e182d61d5a9efc549231e1b2c9e941b783ae06dc1b653dd96f22ddc1e58b7c90df04bc0ef834f0a4221bc0dbc7e10fca1e043c481b6989b05243448c4ca7b707042474a9395260d5a359c6b3142612bc5e053d9825e0e0c72053d7898a49629eac5f70c55202688e86ae836f06dc0af446f896a494c237880910194f4e40c8878a7a317dc31652f38c964bca9e7c29b06714f36540834f178d4f2e395867b0d594f2600d802901bd4f1e298915aa78b1c94391906902790d461a88a72a7734ee45c5849b172512c62588b930966284a258c4b5096228129e1c04b027928ee247848b02a20e82495c38106fa122a1adc35b147522960ff83810cea165a451c8a3114a165a494c9291256165a491c9211246165a9e0c013003a4efe0cd80dea77b12bc0f0812f2286446a9ddc6cb02da13729dcc49909622eca9dbc5d50bb62b629dad38f13fa04cc4eb53b38c661242359c4b5095a283a357c6b30e0e1aba9d8c17508854ebe1a186c70cf61bc29d6c21b1c114eae288851317414dee248937b09154ea60568256a74f43ec27d539583c2144423693949feb408c7e683ab1fe920068c7880123514e9627d93a3838e124a672c14919c946c60f0814927290536074814d236149960389264a3ef47dc37951b187121a2c8d853a19ed23d741d58f52a73f0d3c53f539d9ac22b32824c1e119ae19ec3849048a73714b48c54c4d989a1ab29ccc7350ab94e5e05d8a748ad712fc2b55395a286155a9c9cf2307723c4a9c8c14d08e94e0e38a871f27054e3e097813114dd4e366f586a71bdd4e2e6888deb0772374290ac3610d16485492a538982924d929c3c72f0a2615628d8d1b108354e16218847497fb0c3c17a8bfca5f34be475a5383898a1ae29c0d09702c54dfe28d834f26554df61e590028caf1ccc32b537b829e110a7fdcffb1fa94be697c8e9ea6f3052417244f389f213cc0bc90faa2cb1cf48b287e8a6ef455445b53758d0e11da6b4c1e11ad14dce0a4815ea6e31ce42aa52bf8a4a13e26b4d24f09764afa5e7cbcf1ad14dbe6978e9f07723ad29b6c5b925794dae8348152a6d31a2417e86b0a6831cf49a053678246074a83cd07902c54d9639c9340a6c705fc0bb8442a6c300d484a83b300b2427a9afc4c10d7d4d761c48ff4989f313c3c8535b803e02229accd85205e0ecc7fc51a78086469a94bd2970f294d5e0e08490a6ab070483a4145897a05129a9c8190fbd49c69228442a34f49c44ab41b3807606cc3b247698076030c0d9c769040d059638d87150df505860b281b302c106de0db819295e727d458382f515e5365e0ef91a69b1f01a41164d7580ae1d822efc5bb25961e742ef4d699b1e35d46b44d779aee365c1d58d70a6a301ac24083a2948b12bc522534f83c212ec34481490e6a4d3a994cb2926522c1a9a7c55d104a1e043e3886505ca057c15d86aca69b39247378e74a69700549a4c01d01194d1e39a81e1097615728c1c01323054d161808acaa6870fb44335341897246ba3d3c7a704414cfe1fa8418a67b079c994533b8fc24ce63e39254a66f2e4c1878b74a66b0bdc4ff533388fa074a998d1430ab94cbe1c48476a133426423b532d82360a82995d13321621fa2994c73d23861fa2993c02501ad031e56b89e309462b4a061c0c70006030a992c2d103491d8601b807f0ec2219a991c1730671195e32b86b110ca2142990c0a901b54c7e08f82a0a5af00dc1dc805725964b5c03f531d808a036a98dc1e903494c6612e92caa62f018c1d053158cce044c14b4cc5998a0e12989c2cf06714c1e08992e8a5eb2b7452c834f1595486600e8256a3b304cc0c8407d806a01f21c6c379071941ce2d2907299cb12e4983487b89fe21ea252c4a519c9335e3958cd698b7167c62d50498e5e4862815c1dd23b1128625090489ae749dc8154a55a5ea35ca320c64114a9489e0f29226a5bf168496f51cf8076081a360c3650d8131962d28c64837b0d8c0de51a981d2473a8c7c16d2351220e2a1888292af16b44ab5095806a4252639c04318e50ca61a48328a2df07ac8b7497183b2463a3f4c73d0fd1258607890ce86df15341b7495780860e12466c957119a25841a088e2919b0d0c1a788cc92af255c4b88349119d4b362cf92cca62302642f7824aa61f13841f2505183d24142986c063077e41aa96cc59f00864b6266bc4ad19ad0b9634482e4a617149c901521d8ab6487420d530983d61592983c07b05f230da31fc71f0e3619dc31f53058bfe0f9a981c52b08854c062df83a0a5ff1c9438f854f02a2) (ReplayFast.packedGroup 6 0x294e1be9301073a008423c8a530b2d36de1dc83ad200136c60ea8db0894b077c2524db18c6a457ca354d8da2ba506a68bcd17078d2dbe5b78b809aa3119c2278d8c9a933524a138a649a93509c8b98b049a7334e469882331b21346e6d882311b6d345e9d685f701f6345c13b8ebf0c9e43e42d7804f002618b41f483a70e2a1c7c35d83c510e6301423c8e251c06346c6a884591a91380e89a8e0304723df471684591ee1380e76e8ed708b2380a89ad4731ee6167c7164ebf91564eb468b8cbf092a1c6c13b80ef04d6044419d81ed03d25134a3d4d178bee52040fc90f9226a16bc1679431002e18b4294871b0e3e09dc5f08677087e130c18d4d099a1208cc68b4dab9b6208e46d54e7b9d7e08e473d548184ee22ac9d68cbf0e3603bc1358111067607b40f4849523da51ea762c5a91d8922ae4558164963b27b458e830f15f951fe73e82391d8551cea3987609c4b3d547ad84591c4938a67128e2f08aa38a2455c65d115551f616e942b05ad51ee5658a5915ae44bc5644c8192ae1fcc3cd8c80a8f316942cf8ec2a8ef16842d385ad1fd917062e0822aa8d33adc1f68eae915722ac0b24bf78b8209bc11548ab97ee22ac9e854498b7608cc95e4bf797ee059296bc23925ad3dcea24846d08ae3dcaa24cf5b08b23d52694d4491a3e348c22a8d28a893512423684571b1951266b884591acd511622b8ebca7e308c4a224c69802e31a25fbc10d020e45145fb944904d6193ca348627078e0f14a3b857f228a189c9f85477a2ae12fc9f98c04a8eb51d46ae8d2b046634d2a3ad4751d3608e473b5475846208fc773547380ae3822a38cea11bf61164755546f886204bc72c4a4394862204517546d8bae31828afd42722be304aa35cc3b267a3052589d1ed1625457e39d943522be506a589cafb162645cc52f54698e361c5437e857f0e4a1c8c8ea81a303360b6c0e9811f0549519e09e82daa8cb29147b254639ac21fe2a30c71b0df5517e6bf823f1d61517660a88811875516e6bf8eb104623be2a29d1ed15995136a269452a8b32b5c5fa8acaa8af515c12082351df9515e7b482391da95156607830b147d5136a2a944d1a5d515611a823b1cf1514e76a8e8b0462351aa28cf691daa08e46a3544f8c8e42e4547544d845e34da5fbcbf702c9510e7a98d4707723da258dcb1b13ea4f645335439a87212dc25c89f6a87327cc25e8b2aa2b32c545898b1113d61cd48ac4bf791562fdc32e93ad25ff45148f64bf78e2a1c6c37e865d0bee18b4086857b275a2fdc2bf94490c9e4bfc9ce53c1962a12b458852ff873a4c04a1c944309ca4bfa9d6c26f04ed2fde32e85f70c5a15ec8a2810d020e09dc32791ed0e361c5437e939d0e4a1c8c9a893012782074a5e6cbf7275a2f328f6d1ed2897512c11c823f1cf1512e75a82311df9512632e8276a7274e4c69f54479aae3e641dc8f80944f0bdc513544580ae427e01a909f0411502e0ff940aa8874c04a1c801f088551063328680a80f19d4a0353358b4e08220d9c5ad03654cce17b888092bb0d044ae4f5f8e4a1c8c38f84c90a724cd49998f5e981751045ba4bd798162f5aa20ca7506822d9a99ac1c7099214e4272849297e30bf45f8435b86b64cd45094c0782d605a46034c4d85fa31328acc1e122b1500e0ef830f285d2f5ea018bd6a87f0d045b44c618e6e31841b8543da48a10fa5b7cb6f150150ee00c802701bd50e638f85bf14764ecaa1bc1e703be290a45dc1df117549c6392872324e14cde99b8a04a86b077c0ec89dc92a7229c4a94aa5947204bc5525433827a0b72a18c71b0e2a1bf2529c71b0e3e19da522ca4514a550be39d8370a34f16b48d348a7914e1f1618787c4a7e31c6c38a93f10df950b68e190aca857046c09e54298f0e0992a13c73922b150960698535197e49a2a11c1e70e7a15748589168a83b507453f5421880e0442a0fc7150e3e1aea5b7c34116dd50761a08b6ca8371cec32c53f18a724fc4671921705b550660978a04a4931c94391921720d20b6a1e1c37d0785302ea0181df03b2278255ecabd06860d3c54c4abd98160d0455e5217a6ce0a9250ec4951439254e4a988c0a3170fbc7b051758cf612b4289921698c33184357502b897a40aa83cc05b04452a9e0a5907924912a762909174868f0d141a38aa68f93149c8c547b38f661f2250eca9d1439505e02280d8a7bf141c9ef4861906a2182a0ac2c71cc5504e7b486a51ed950467b290270d4e408aa07c5f70c51503642e86eea8174d9c017540989f614e2a03c12708854d5e9ab9074a74b06fc2b4487190e20202956c01325593d7e38d871f2749229e3e282f7114d25be7af8f7507563d5a4a9c96f05ea254a6f1c3eb07f2378a8fbc51b23ed4c960b9932506714d9e3928723023e4d9a611c4d11ec930265518c030692308a54bcc09156e0d0c54b4c09a6fe0d0460454058c1a4112949c479078930162df83a497bf0fbc7254a8f81e2109a33fca8f17be30141a28aa488df19fc23750a1806a4282514ca2905ee28e25fecbfd2525500e0f381db03c2276aa00d401076a0eec6a954019f120edc6ae4f859f4a3e141dc8d58a7ff35fc7e683b920454ece2df839c8acf07b42b346518af6194279ac2b31e693cc66138aa506923012520cf511c460aec7984a1d9482287254ec92b27650cfe19f834b069a)) (q (ReplayFast.packedGroup 6 0x4eb44b08ceb00c610ec32187a10e82198430d905320d64c6a9e0c02707c94eb60858ceb81e2190c3d081e90222190c3a08661050a15463a091308877190c3a0866112c20e441c7839306fa190c07887a10aa21d040f486250c36188421d8495275a165c07093c10e4e4bb418d8873196d10ee3a0864303d2188430d862512c20e441c7839306fa03c43d08551275a165c0708ceb022203240678285005e10ec1b74ceb83d20efc9e08ceb0e4d4f0682987210cda074c1b78153004a0f929d6c64312c2189407887a10c360e3c01383e506de165401590faa7471d04330539b8d2212429bcc747098a158a9b3c13901aa06b251dc57b0afe28ec9bd8443003e0e82994c5fb07cd4c961ce93b325f3170c39352df889e119c81e4ae98baa2ba2967c1fb04e1019e033839e89ab406482184d5207949268f28278a39b18f48e6924904c94afe92f81009803300472f4779807e08243bc8134a56b0dfc2c785810c561022703ce071fdd4a862c593e4921f243c488802ea38715ec2c2862a8117022c02e8063085545c6031808a8fa70c34a3641458bb605123d8c71b0e221982195c73703ce42b425b91c283631ec43c387d30fba0cac0d89170a493201c3da51958e8e41d2727c73b232a0daa60fd2b50405302664b931b0a81300672083ab1c9d2a865508c010692307a560c34315812af655e8c08984f1ce43978c26a4633d4c1da8f68894313fc25051a38b5a51e2629c1a318a5453e36892bea0e30bf49bc4f858c7a468a76cc03525bd3a362d391ce9cf71d1c9eb47cb8dae1f2a529c6d1273528761be90708f8707dc3e1496f8c9e190c13b47238e460592455c5e704b11c8e38a8f8524b23e14391914f1156197413b93ad283e21cca0f8ed72696193c326931719f6182431a871f12de294c50e8f751d1a08cc76c4a53808e0b724b7ce7b12de294a7c2c8ab229e1c8ca0f8cfb0212043c268915712da0b7258ecb1d24623e1460c5231861a0c4451852179ed23b541198e8aa3933dac8b0cdc307f63d4a8a7d14f02c9457e39a8558a2bb4b3c1c2514f8cba453a8acc17524d1453e4558cfb0bee0214391871b0e2a0b5c37e82dd0236453c31685352865453e39182dd05ae046c455808501061c6c2bf8581226b41ec13b50019dfa08bc75a4ff787f2370a7c2c30b14993df600b801f01191c8e0b2865d0e453dc624b84af1415246e2cb88a31246128c48d4f5f8806458257cca6115f20d0457e4f05932e10c44d14ef98bfe0f7a76ecb77287e29da391c72302c90ea61d48fb1075e3f421d4c3b507523fda76bc01900420232758c2331c0d38b603193009a933ac477c8233204534e62268e6508c6112473547238e461c7c7164b1b9f4a3b941198e9694733ff42054723915633ec391827692d33b8c76e8e948e4725a4455864d0c9e4c5c077871b0e2a1bf42fb860905d218d439181ed235a14cc292826f0c5a15fc938896d14723fec7048b1b1bfe3c1258dcb1b159634e452c4a3985d218d453a8b751a722e424b6c04727891c8e4b488ab0c9a193c98b871b0e2a1bf427e84950bee182417487230c6a3b5c3138535099235cc1358f5f17ae28e46a4896d1c493d7e38d871f223e0cec45293a29a933dc46a44ed7915625a49a5864f19461c6c38a86fd0c9a4c5c0778ed70bee1c94391871f0c5a15fc2c08583021e3d7c992852d099249c424992172492071c8fd82da9ee34be47718edd84663e6274ec16322aa0da273ac3eb1bc102f63cc876b017919e62d680430cf138d622c8dd292d325a4262831a9c0f40f422b8e7492d322ac67d810f021202140418ed7275a50c470382d112d214d498d93d102e21604a0549699c0e4d9c16884fd074e125430482e9054e1c94391863517ae0c6c261815303a638d40bd8969281537fe22a846d1bfe08cc7344dfb9bf608cc8938fee9c6b110427e85f7242e15fc31683e928f638d471292b31d3a3204700cdff288a38026ffc45508da37fa74ecedd254237ea71ace9d1c123dc422a846d1c693dc67b894709d3b3eb477482331d393dc61198f889c0f1c9439182db20d20c6c9e284c3033248c26fdcdfb1c0e08cc7244f059d3e3bb41198fd09dbb36cc6d682331bb13b5e08588aa9cf750e49e048ab915619740b24d3983b236325f9c1ed21a92a9639c91c926e1290e69c8e7b047e08c47824a399486517451c8c13286e363251cc1e11d7d25b65eb92b3284e2fcc51c8aa5236125a64b689691b1a26aa4b6d2b3284e25b275fc739229e19626c6cd8d285d36565ba8881171d34ee57d8881162134ce2d083b300b2427a0dbc12f036d22ae45581649a2f345c7838ec30462365268bcd171a6608cc69d4d17847e51fa455c7151156496475f871f1a2e22ac976887328c93afe38f88ab1c5b4bb418d4e25a83a2dfa701d4011f09294e9e09158915722ac52981ed04ee36c6077811094a7345c529941f09a1194632893d0962701ec0b14a5384ee09ac077864f0c9a2c4c31391ad275a125468b85f711561c6c65f8111067607a46d88d6128f6294c16791ec9b6309dc07788ab022207a438d826b197e0cec58991ad05d2125468b8609181636c2589d3ad1a2e1824455871b0e2a18d49e8857b0b5e1bf413b864f01de09ac65f8111067607b40f48b131ac24c041ce801d08f2328ca044b1398162c4a6a4cd492651) (ReplayFast.packedGroup 6 0x23c44c38985131226042eb867b09a9087620593290825053e98482830346152c0f594b520ea1c4c38b821d0442066452681cf2976051c935853122ae18bc394919500e20c6c0a782d310e641348e48f6506b628c460c414fa96a4c2414181eb22ae4654935853120ea1ca410e87130442068c2a58717033229340a381cf29761d3c18d814f21ca24ac388913505ad28c625a8a308e9f0c6c31787cb0e9e21cc8e48b768e9f0c6c31780710e9e0d6e1ad8a5d97420a2e1a18b68850752d40f590750e26087411087170a960a2c085828286b72ddc5cf8a0706b612d46cb428b9256123c2488063051604949fa91da949b123c480859522212406495848f03a60474930471d8b4a434a20ac59f1d890f461fd8eb684434c24298926b22ae18bc110428f889211846fa40bd807602f41054221a61214c40f5919504420a3c58e8f6503d6465418d428fa04a042c866422183d64c24298926b232a455c14784150a9607aca5a930920ea1c5c298822107a21c74078943d203e11247e9474f90e6472238ecc890b0a0f7a1e8d3090a6207ac8ca83d1051d08861e082208853409480283f51bcd105620a92431789105624d84b514150f4608590ba851f0a3c621849d14990a3e24d84b514910a2e08481d28443042c11042898b1e16043144221a61214c410e81eb20ea1c54a5a822119320a249a483e0851349ac078842b19b609c413b4221a4d64c2429891570c5e07ac83a8715232a10a485d8cf10511087e0fe92ce843b07ac83a8715261214c493594b5232a455c0098015019e0214023821f01de18bc110821d246a0f8485d8289a7723fd45c3422183d641d4389822109220a0e0e381a4844307ac83a8715261214c4a5a82210e06436c98b82710b0a382c12c422199320c24138421fa4d609da10ec39f074610a42c283e483a3476c0d241c58e9e08820d8c1c5190e1c740d881d1082a00ec1418c77043a0a3c653421d822a0adc10f821d16890a0e0e28c8703a200ec20a81b10e3a04541b2921b194e087c10e8cf5168908760f982890506086c10e8901183d087e1b38b3305062cd20e8c71d18da0a3c94081d1194d06c638e828f194e06c4636928103a30a2c64e41b1854e0714643803b0362074410541b1882a087c5aa8367166a0a9c38e81c5190e0d943c887950fea211452e8c9d1ffa4a1c12a8cc719a6179ca5e85a707a245fca36861322960d0c36281b094bb0a3c653871d05170c8465e421f851e329c1538cbd0e3a0a2c14481c5190e0d941b38321193a3ff4943928104aa331c6698c6d0bce0de4a5e85a7211e00ec8bf87910f360d0c10f8b388e3b1c7408a836506ce2cda38ec36516a507161478ca7022a071465982df29822b1a0e2c7250e2e0d9c13b9289051e329c8318c7719aa32f462b871d06ca1c5c0e281cb18da06940c48a5d064232749438ffd19a61bec20686e9297a2e8252ec11506ca297262bc7250e2e0d9c6688c5719f64a72668c11506ce334411c8ac2a983045411b8cd0a97f00e40c480c4a97b0d947fe9281198e0fd463654bba0d247c24ddc1df03c626ea0a6c63d029920ee2f78616852b16ec16f82370bc220ec82d87b90446002c14a54b999f60442a43c1f501321d2a627c01d290d1e9e627856f0ada1e9c1254c4f840e313c3c8857120ce092a627cc4f040d42c692b90b1285d48262859208a96f1a4424547058e0e1c14218847509ba206440653e1a7c2057a326c3670c9a1c9aa5ac527261105e60be8178a8f70114a3d54a789a2132c1c794a68acb07b42b254a7a94e10aaa59c865279552c60bf86dd067152be1e284d0a95b07040d250a38e2a1c4c851417982f200ba9edd1950d224f6a8dad1b506d952ae8f0836ca7834f042cb54a9884a109c38f94a7839e124a9d2c6d109f5467e0bf919ea29f1d0c29293a5229d1b6636a86d90b2d529632187a0a9471b4437e54a181e210aaa4fc3a709a1527623c84e1261e163421e549b84ce4ac2a4cc11d0a5210fa3fdc7470ac50f3e01e83cf0ff60e12a4bc65d0e4d4a9e1df92a6a2c70b4c8b154958c5e524e3a19258a557012495554918e8a1982a47c745291b1a4435c548b803e04f21e6c23d079952260248063077e0232a43c015010d521623c843c879f15242a283cea907018c1e054819efa04f2a3fc06325c151ee055802ea8f3029405587a0879f026c1e7547380920232a38c7490ac551b62f683d2a8d71ba42d18610a39b03a48e6516583ce4592442c1dd00ea221264cc0b51931519603690daa8bb1a4435d54458e92190c2b481c30855436e2e383a09ce3436c10543eb9ce2392c1f58e56a87319c433687269d4311447504ebb88aa3aea4eaca3f13aa01d458646ef8d8a1424377518983c64622a1bc137027203caa19c33902521b7436b843ca29303a48a4542d8e7a50b284bc12f093a057c84b8474a85b079ca16541d8d1e1a342cb541b86e206ec3f087812445502e2fe92eea8130e1c23b525f83c6497aa00c68709521ac2851c38f2146073c21553e583c601d492fd25f02054f5e0a586870e6e0dc43f08781101e219445b925308b21ab29bac14b09524dd2911c1dd244545568aa942ea78b1c1c1b853ad8e32130c97652578e72495a32dc70d0cb533ae18790ac89b318f41b185450fc21f943ee880f037a20d426c847488771d0432191f301e2)))) (q (q (q (ReplayFast.packedGroup 6 0x14042aa882904c6230441c42638d1224cc177889082070d7c494849706fa0dfc1c0899f12724f7c44c85110a8615540728c190c7607949138821104e3afc3c388350eb60fd41fd82630d92040c7d7837b1f8106d648689b1092e156c0da899f13462264288855503ce487c4138ebf0eb6477a897d12f12194f7e344894c8e174e04999854913620d7c494890d0e16260c4c293991302079c27f86cb11064b1641092c512911c2e4869381266626c42ad891f036b1c2c28081b48e170d7c494907127bd156e38586391356268c0f3816d0ab54cce494898f131a13fc4a593331219477e1fa91de9253164c2c0858f0b1224a2a62c3811f9611b4810529da4da4a72a61c13d025e52f4a60ce4108aa398aa5ec3811cb151de09e8e62a8db11546f7540d8052006c8ab91ad01ad0cae186832aa7df24344a98880a6c30ecc23b5141a282457a445c1d703ba222a967c14b116d443e0f093eea0e31a244a748a986fe0e044544f8587d216042c7837f0c624d8250bc5d7280126b634490711b2e1ab24ccc14912a9265639a84970d5a25ee344895492ef1a24465497599d624324aed40d104524d61a78c769257257446e48c18c6a109245ac3891f09126631c863b131e10b449d4497916a125c24c88b4915b039c07289348933230424e84991159230624d9477092a443a45ac8b5092a4b3c49588c112ea285c4bb84bb12f525d61be83c11159230624a92cf118212e425e89ac9183125496788bd096e230245ad46d132a12542c985810b1e162445a84b5096626644ba910f9cf6443aa36c5930b02163c2c4946ca977237429a8982a96b164c2c0858f0b12248aa3bc49d1181125e24b849d117951b625788b4a6ab00b401180290036228429888ae92571254495871306fa0e04246d355091907360e68726a84f37c46ea505986420a5c82c90eea7eb05cc19a53cf880e037a9e4d2430c5149460f885a70bda49441055349a7920e9c1e18023003602321a3c01b07d24d2219fc347067d4f26014802d0046006c4878a1786fa0f02488c0350b4e285c10343c386fa2f3c1e18910a68716949a153a58b5a081a9ccc63b0c7224d649a842d12f9403e1bf83811f861154807539783be0c2ca1750798b7a41e2736ce6d08ae40da400c50110014e061be837f151d4dae1bf8381274934e624a8d38a43b14c490e5361a79242ea921c37d06fe490a9a9c525195132462648c9109254d2601480da8eef1ccc07386390bae1dda6d5c5930b02163c2c488a2917318b485d48a99172467c4544c5798ae36aa59bc37f166d22269a38888a21f443c1e1509ba13615524d8d349135a1ce44d853498e661cd44d548858bae2212654c37f070232a2691c639284d234669188d0a59f1a44495529da3ca00a400d837f01ae102a944c527242540d62628d1a885b193c1be837f01f210b26c4d0351fc211548204d2391420e9c011801b1116022403b8d231a3e35ac22b8d249a3f114c2278d1e9a470e046918d8908d2359a909c17524254a0628e8507134d490e3218424a43b479495a521b8ce210f290cc4c3291d2f660a58781101e22dc2298472868f0d3c1a3433f868e0cfc5ec5205868645d28facf6d1d720af47ce51e78e4e13b454a51d18dee1bd43934a21a3a212f425b8a20a3a32f9425d8a1ea34710043d051999f9a409c2368e5aa317398c8bfc45720411bce1a186f2a2d702cc1f351358b861a44952512389c61b7a716c6431c59436e0f691948bef17dc2fc8726a1a712ec0a482fd186d3cc6074863d243930362898b1e89b74d4c26d4ac189c214ea54dcf3115822a6c1a78c0c95830d0456050cd8d16052c9c09198a1270fb47b04ea9a8ee468c754501fa03e38c42308e3ca03f118c2328f8a86331a4418c4df79c9a11747234df1851e37c422a8df69f6b170c34883a49d8b29346f54eaf80820e12714c0f101d60f8a6cbc667052d346e3a1852f0ac5318e1908c63049933d6254814b27024dd266ace7b010d334e3218c0499a303c4a5249579ea642948498956998f1d1c2609258997b07949cc42958cce0abc14a49c9939232f44df807b136d32f603c807713c5272656689c900ea28123c6c3b91f6a4b323aac4e1280d10ce1c794a086f701642dc837b0062166c0fa80990bde20c43c687f70eaa10cc93f4cb387f63cf2653d3971391327630184e707c9322605a860704ad2a56a1c8442950f13842214a57a2d603fa30bc61720be43ba40dc23f26c10d1e543833f068e2a52158ca910562419c3c8908e8a9f153c8e84805a3960a920dac3cb0d9605b48c784df103606d44028418891312241d247e383d206a2082cbfd14ad03fe07f81b50209196e39987e10fc62194429865b0d61321e1b081490f1531de398816b0a1e06522adc5010796137e2ad91e709bd31b611a82390d61315e11f8d1a98871b5c9e7485999561aea114c229044e161490c47cd8f9a216260fc5350e01157625c855c983318ec39c909b24ad2f36271843c96d33dcc7144b1d979a2c320a2c21b028922c658e8dee915f22c4457802e8487175c1214b538862494a0b0c161168b077c8fa4b3787d20a2485d4b358b420812599d1231d5d2c767ea83fb206529367e883fb205d28c62fd83e4930f077c9eb48f1a6d6074a3a7c5910b0618c226acdc306b7462c7a94283807a0e1490280be8443) (ReplayFast.packedGroup 6 0x264c46a932311650bbe4aa84970a6226bc46184a103c2266417e9142851314ac8cf895883231cd42aa40d981b20dfc806812d86fe0e047df8455200503660728929005a006c1bf8381025a03648cf93532512258c33d8fd52042115ca3b40d981b20f2c48f40d985de0362096c12d09fa137c654837a825b04b4072838106fe467c484412d81b20394921812d11660f2c454412d81b2490c0c8812d129a0f2c4a54191933e0f2c4c7412d92520bf434480d90ca6039424b837d07021cd42aa923d1ad24d3c8d8882500e204b43e38865078626b49b486ad18da13443dd859d08b211b41d387510f7e3eca06cc0e512520dfc1c0828912be467c4d180d9136226ac0c88f050a0e125c1be837f070252a44c883cb1f7e155488e834683230a241c0837f01ca257c8cf89a306fa06444cb94a926fa26421a3c9510d12125c45f814905fa4e54356419192520a24072895f07020dfc8cf89a30a0e03644d5868707020dfc8cf89a3092e25440da880b104244cc48640d981b20e041bf80e50512257c8cf892903223c148ab89b50cf640820c8c28903220d1c4c8419185120e041bf80e512be467c4d18497079606447828373201e404a1b9c3cb06fe12fc8dc897883230e041bf900281b30a241c0837f01ca257c8cf89a301b226441e581911356125c9a4837311c200b400d84bf027a22fc9ec897881b30a241c0837f01ca257c8cf938111c20fa4014801b0702036444e80bb068e3c146f2434786fa0dfc1c094a883230a241c0837f01ca257c8cf89a311c205ac28383e91252125c014801b0aa61cd488d853910421ffc1a3893d235226449c080d9113a162405d8dd708ae06421a3c38106fe467c4d1842d24ba2642144c28907d216042c7837f11710a261f480290036037c24b843505120d1c08583c306fa14cca57428987d224a414485010cf618348194501886a0fa4072802900360df41bf838112c6467c29f89a7166e068c2808993151e036a280c37f07020f2c8068e5108b2400a21ac3e91252174c144837b086a24c21bdc3e906f6147428088e48ba70fa42c0858f0c5a1c022c9c0e5121116261bf838120223f641f78df28ab73e1c22a8f9e8a1b1c6437e44df8a22141c4cf44358cf65012110cfe71bb20fcc7e2416d8de6443489940e59252137c0b6851d01ca243428690710e56125c28693af129e21dc17b94b281cb24a407284df02da3e1494484350cf61a241104435921a14743958497275e21dc43288a7279508869ef8fd506fe40341f485810b1e0f2c1f6894b279240ca0b6c59309be156c2c4928901ca10d4494837f070225240b688950ba649b411045d3892e4a244c089490d121424395935505fa4f2c431885d275e24320b6d289130205b428485450cf61cac24b8381115a174c78193550d12077417e8c8710da4f2a2e9c497005a008c014801b025622bc0ee8c4c8b2703942ad921d0b1310d4464455ba96a24a426f890d0a1b1b1c0f392048a0313f4909928089bf039449844a191060784461443581ca10d44984499837e1c442b44435869224a40c1802d00360e0433d813d22250dee28f8521131103960729353195213f41bd84970b2616042c78589121a0d045fa892286f7039465484fd26d60e041b79353125223744628735092e1554412882d10ca1cd44bb8167092e22840f0837b062206ec356933108b253121bdc543190e232a1b6c37d070217547ff8d6d089e362a131c1df285d039648f80e50e860df41bf91570206098c2b4890d0386109c1bd836d11aa141c92d436d8a1a0db20dbc737036d0dee4948737092e00b401180290036234c457850b068206de18781b686e73c14801426389fa03948ab891f119224a4486873703b20d0413187e505e10db6486834103b224a439b816d12a60db43f287890fb6064c8c7812f11650d7e6e8946d1bc9098e1a086cb07021e243ed912b241204ac22c911282070dfc297940d0815039648f80e5020652d4131890c85df490c48c426389fe125c8998821102e0bbc8c7924304c50bbe27f8929092e0bbc4a442639252125c1af410381ca24a4081862507d205b418f837f0812103427e94bb0a6a02e4486873712560652081c62506fe040c29a8408820713fc49484970206232c177890c8207125c89740e5924e040c48f80e5296906d6218939081cb26c4494849701ca06d49c082630c7213fc486835f92960bbe17b92b284c726c4365854506be24a424b84ff0aaa208441a868904c6175c4764263892e426a0dac6cb0a8a0d7c49488910d1206d441a8821111106d631c863b112e10b444740e582da1b2c1af81e510f624a424b92571042205c0f2854507d21b8427f84df09ba10d40728887036a1a2441a86390c76262c2168936836b125c92b882710a620841b982ef106a196486186850bda174c84840e5892e495c416882103ca0df41c081b505de20d43418493028e1e2c07280e704c50bbe31c863b04c7252c2168932836b125c0f2890d05ee42c2081c9b106be24a43858103130626149cc8981112a150c27f86cb258a438a081c92906fa0dfc1c081b52666040c4d589a3094252a44cb4103836a4ccc21689b106be24a408185450d96098c838893b0932226c38788790a0e03943ad8853103219648c983f50202077445e42638d96151421689b106be24a424b837d06fe)) (q (ReplayFast.packedGroup 6 0x3b6c7bd82331d21006601588fd01de087c38d87150e4614a437f86090032242c492819505fe0bcc4a0419591fa1bbc077821f0c6a393a00cc52911fa03bc10f872301a607a40ba80188057242c47e81950a0a034c013858f0e1e13f410e4019805600640d3470f91fa03bc10f8635032a24941e189210e1b079c75f450591fa03bc10f863507861bbc282870d0e1e07643dd89a9134245a466f87e513661e2439190eb12891eee47e80ef043e18d48b9470f8786459c46d470d87861c3a282c3c312d6233c4b289670a0a076c75f4195878607e40fd870d0172042c069819514861c3e387899d0a16236a387c51509fe235a0cac8fd0dde03bc10f83c309fa14ec391870f124a0f0c39d9167133a065446d470f878625ac467896512ce250c0b5873923b11c3630480270b2223f42c783e708191b261a189068ad7246c58d43c391fa163c2c180270b220f0c2b586c9235a07b4077862b043e1c548ad917909fa148c37783e70e1a044405c890b0e1e237c4d98c7713411c3e39d870f11c626940cac16b03291c3e4638c7712391c36085840c8e17077c18582888ddf1bbc379c90b118e0d0448346ef83fe07f419a833703921c6c10f46c991fa15ac13f46ad8a460f9a2b5c58f0b2a160c2c881fb0b1607f4139864504e2070c356856b2542518a2b5c0210b1615ac1d283c48d5b008400c8086878723f448983c30d0b239c33ec02103f207ec00c808723d9178662b8d091a0d174e3a38568878716442c7802707c6160c13980ef043e18b438d85d32876042c3e4915707861784492860d125917860fc81fb1a2d0f0e2c8802707c623cc47a83c32015174e2c885831171164e18593e48b1f03e4327821e85df05fc17745898c9209c224bc5d7092d160618a86bc8aab076c28d915e8a030e243ff880b08361c3499744df803632fc06791da8527088c2b9829289af11e466d44a186720cd430292d2892f079c31c8288891b500442f9374889b128c967444784ce09da21ac1a30156465a216c57125b5105e2dd85a1046617821e1c8ef11ee183447c43ad8e3e1c5435c43818d1e17221bfce65089a34e4736437d97ca22045ed437b8e6241dc1b54373847238221b6d0210cd63d121a3c46108963f6219ec45d08b6111c7ef42fb9b963e5c0c58e3285df07fc0fe86dd06790a2639d9080811302246a983b31f1102261d683ab1ab900b665f81a48037006c044802d1219022624b934901121314a5a410383be455445b402d8206125ca1640298a222202011c7450d71006e00d8023011a00b4011802900360a2448742e5a7862da20dac68b0369040e0818daa85130df46b0412d8e7e1aea081c90d061623aa072c72f0ab103667338e4708aa3c0a044c92901ca1f141c0837f0b26467c14480e50206078449487350112125c096897701b2220c41287810f8e219435888cb249e434c11c88c4825b164c096922905020e041bf919f01ca040c0f08929092e0b94177894d0fca13fc414888285df040c072897512510b960f087350d120524172428992520394486830f1252040c39a80e50112125c1be91d300e252bc1e141918a8a0a22081c0892969039604488bd27de039427f88a881b3036427f851511b1036646e850b133d022609680d9005a008c014801b0112040c457408986fa0e040c8812d0e860bbc04484bf09190bbe09680d9235a2452044c12d01b224a424b80890a5e14cc1a38949112a222c469854506c2052417e88ad051304bc9f04089825a0364044810312e50226011801b01120a2409680d901ca00b41b6929d12b222541778077027a0bec68f812f1a490db6011801b01120a240969353125200b41b682ef027a0bec09783731346227428580771a490dce1be85d51ffe113c724436d81ca24a44af836d11250a26096810305110db603b836c85f700b400d813d11a10bbe36987430a661bf2144c12d22ae0a220c8c12d0206455c0c8828981b2234c01680230052006c457813d025e52f20c8c0d912fe0d1a096c191025a2394016801b2986230a096c12d032226bc06c921d13110646494867b114e0c6c7b6412d892e24a409685130322209443289050d124f2c17b890c825b04b4494849707020dfc0728963233e269c27f8191104a21944ca895505f623ea096c9290e6a154c144854901ca125c1be837f070219ec4b1897b233e269c27f8191105204b44aa836105de115426b8fb1082e20e2177c38106fe03944b1919f01b22624494901d298a0bbc29d434781b203941bf838112b2467c4c0428985120394494849706fe0e041a383731faa4084813844f08ae40b4a60837b0e5610b44ad898f233e06444c6853b1046068c42e840d0c121bba216c37d06fe0e04a5484ca86f70df41bf838112c6264c8cf94a9134e10c44cd437385120394494837d06fe0e0433d867d025a258c4c989af233e10b49c09243084a269c49f889f136a18d427f922703ca31fc75f434781b20394494837f070225644c48983233e19ec289853720590a2606c892906fa0dfc1c0828929520d1c4be91e50a620dca144c0d901ca24a4016801b06fe0e04144867b12c626244cd88c3233e48744d3813d28de2392144c0d9005a006c1c08fd52042115c22794c1205a04f41448531209d0dce06c92b512f90a2606c80e506fe0e04144434786fa0dfc1c094a91296) (ReplayFast.packedGroup 6 0x4fea472c8c92871238e464932491c3232497d46c191921b0246fc8c9239523764648a1c91b7232491d47c391921f0a46cc8c924891e26464878891af232487248d59192440a469c8c91ae51bce46486f28db7232436d48d1919241a2393c8c90e4d074e46481d2919f07641a094ab225523363a384c12919232e2fe8255191245da464cccf1196232467448cb99fe115466748c9a0c233fc2368c7c918f062405e48c5808a042c461d0b301b52306847803b252922fe0f08687236522f63c987510f7d22ee60884a3145d22e601a823124cd22ce3749072915f009412c430186020c1417f8a2e860327ac1808afa8277011c09d48a9987e22a452348ad8baa176453448a9894612e461c48a7802a00940a048a38a2613fc5de48a18a2a13fc559489f8b1a15fc316489d80262fba44dc4430d9a1bf22a5c3650a961d0c36985be9133145c44048978a4a456a24bd057092d225608a8cc304663212449ca2d13b20d0c4ed48918d164e42447c65f292d1be630e86230b2d15362a687230e7e1b4437c8727111b187c31387f8911701148fc4889911212b425789f6911327cc25a8b2a910f338c15248838e8e45e243dc60d1b1921e6097816090ef3dc4507849d175d21b603592fc90c705fc36e926308820ce242fc1730fc520b68ab84ca8fcf20b43f38cea90bb07948ba4853819e4c6a413d2b10e065192411c6d10df5179605393f68bc704c4180849d02964ddc1b440cb819604422b6c5e50ada178a2dfc5bf25f1006e00d947a8db3006c36c4179803605e20e8c01b03a1205e00d90c69003006c8ed47f9803650723efc01b286d1f4600d92f28c7f006c31f47c9803641423e2c01b24c11f0e00d90aa8f77006c5f04789803647ea3a7c01b22751c3e00d907a8de7006c86c40e180360382319c01b0c6500be00d802e8b2f006c2cb46f187ea0fec77546ef846640ba365c1130cce1f0a364c1df1d39125e08a8c93046e320a1bdc6910986332a0e6c1cb039905b6398816c83b7076c1bd445d861a125a1a3c45d068d1b1e07891a28abb07842ae43cf87de0f3a1e6c5a107991a16073918883eb07840fa467d80864e92244c5c3091116563388bcc8ad700ec41544158b5a1052282c1e71375137626093da87871a34976438d8e7a309a079c01b04ba0064079415d8c7a05721bdc72f23ed0ca6a2794a084bf075c54e41f58a224fb20c9c5472429038e0fa838c80fb08fc699402785fa40aa010c8e70ad6038c01080270a6a01f4304870080fb038c3428021004e14d493480d3032605d448e91ad12421ce400c863b0cb2215c3ed81ff03fa008488f89070d96038c29a840b079213fc8c94027922616442c181930ca618b40ff81fd0042447c483868501f6038c00c81f9004e07ec8ab89210a861ce4194832506423b447a18e8504be169c6598dbd211a350402b807d145607842ae882d190e240a194c9130b22160c0c986530c5a07f479283291b760fec789432983fa07e474081fb1d9a009c8468d3f0462239a0c9c0e30042455c342819301a607fc0fe911f0032009c2c88907124a244c490843b07c6245c52983288327064c4734329900224720c9c1930d0a038c01080270b2224943a0843b1226189429a840f217a0f9a0c9c92501c600848ab83e90d0a009c2c8843b07c6294c28282e91216248495d891c82d303c43d040e381c607fc0fe8021223e1bca071c0e303f63b8a071c67d11cd008647386850786038c0108183119a24b41bd890b120e0ca4398897103b21b1c0b4926d0fca1f7c27e85230f121f6c42e86f10326247422c84dc804324b4071859507861a1401083c9003209744858277118e1cc466891e50e1e245c3ee863d01d219f4a1445958d92242a1e1c3c3121515ae0fc81fb12d10f0e01080e30032097449688e7120e09d43a78913068607e40fd8f9b1dc63a541fa82311b96042c6ab402180421bbc071890b125a231c48383430032239c1e1801b003209742ca85830b2207ec2c58ee104ee479498593c08043038c00c825d0b2a160c2c8858b121624b4473890712420d0c8b487e10fba1e043c3837b04ea19f48a4891712c200841c789030ff23394451402183f207eca3a801b0042162c1d1859503f2160c2c881fb077e15aa387c2f122d222ea377c0e303062334496870f065307fc0fc890b120e248439889710d8e05a428d87e50fba1f7c3c487d110ba4bac37783288e1f24b40718183119a006412e81ff03f2242c483873112e21b1c3f287dd0fbe1e243e8885d06520dec13a926d09fa44ac377c6f102560aec16d88fe8cfb00641e1c21b12050dee00c825d04ed038e49681ff03fa0cd40b980e3118d0bbe01e928481c7038c1a7890a81c7006448180e30436239a071c1fb03f239dc0ff8ecf03fa3b2419a8173066e1b0c177831f1216239c48e88c705e6143c0ec8c7706f6337c01d82b90b5639c4544401991ce0f0c490867d11fa006448581fb03fa1914138873d01c6164c2ca85830b22162c451467d91fa0064139888c8b1f1d048f9401991fa16442c7802700320f8c0fc858303f619f431691ed021642ec48945058a0a07e40fd921703f207ec800450583f207ec90b8237047a39e20d3c0e724bd00ae7428e8b055a37f200cc67d0056006447e85050786069c48588c7125a468449045058dde069e2959158832b))) (q (q (ReplayFast.packedGroup 6 0x39ae0ef9149218a0da2733ce7b10ed399688c8b830616284a72bcb4322922ea2727cb7516ae32a45024e4d808e5202721d297041538ee56589e31c0b0bd456347b38f6645226fad275077e172246ac11511a90f0e3a0802307861984347874e97bf49b45ef8bf29be72e545028b7510de29d26f2c6430d8e429a69cd2b31a72283c0a48b5c9b572dd49598b8e9b532e545028b75246e2e3a6d3c37924a1368e501807b1595367e6cf8a0f19522d726cfc8a32565362e0318e2d07460aa43304d739786283c5e093e914fd35b624a926b0c8135a65bf8b83140641245c245e383be178a6add32b1a9a280c0978a728a1314245db4d4da6562dec5018d41a3562e1245fc64116fe2dec5c188bf14052e665038b9902961b2650386c916ed34e69598d3899eb281c5bb8b99173e077c67a4d398d92283a699c29b062934966f5823f1a21347e76982331e9d347601081ab035a011c4004d1782f213d2275ce991ab608fc7d4417d8b0e05f4275802f02ee43b2684c0b31281137e40088f08353008426f81a899ff0b6c220837e86630cc409182a499d7188430d865f127d33a636e93a682fb05f40bd86de99bf197c6518a3109e2258436885be89e304240878ca314622584952935108fe074c278888e9277188430d865f0cba008449d80e10e9e0c6c393866f05ad333e44382da998b0b6c70582a4998735347bb823f1d1d32ce397912099570e6c4b04ca982921b22649c80f2335321e4f98b0505ea2bc24ecccbf0d9e43544ec4c8591a204f24a0c8d71281311610d9148956b2284622850b1569228628888a0966314542888a60962335845884b25966227e45858b25061e261a63ecc7d10da23c263ec5e5197d1a5634a85c8934b1a544d24b33966636ba63bcff71ecd315e29d821c989b30e461f82391dbe38142368ee8987f3e247d6846d1c7530e66af8d5308da3472615c74111c751843304725a14e238a38bc7170e4a198231bced30c6e3d1a602c601003a301490c9300984f018c7169219180930663898caa9827010c2dd8233126d18de01b863698233e047198bfd88da3e725fdc8d1278518de11c863687cf0f9c274841297df02cc0bc83e697cb21cc9d04be187460e749f98bdf880633425e6cc2d147f30ac2518a3e977b51545864b1195f6508c5884b3795f650b45884b0f962227ac2518b0e95830cbc4ba493990da24e40e94ab3929251744714a9da1924c6a143c39d073e15ec1434a958e821bea4a1cc0f285a30b2492c943124a0b0c7314a8f9faa29a68c38e40924327cc49089f094a712143934a4781620962358c7330d6126ae4c18e728bcb012c2f246db86ca1c9c36d89aa945f3d4c3538fd4945b1fe435c4a299c4e3db42368f52944317dc3154a1da27a08aa40bc0c9102d276e2fb86de87b7103420983db0a75164647380de8b0716442c1862a92ef00744bb49d990da0e924ddc8e521f526d6322825d00320d9c3a287f90e4d26ce46a822c936311a406c49af81b211b478149ad8bf226ae36b85969353153c34a8596934f1344a2e84c8934b0e542e449a387720ecc7d98fbd08a23eda42ec1e510ba1c2466b49a1809a4c8221cc4390995267e322825d00320d9c4cec6211275266e81986a7205d26662709184932f115c2368df4932b236487d49939b3a36a422a8da293232f7c72b498f9b3a369c1f68d9e931b48d48c2498b8a822b042064989931211a42358f5a93133d642368f78930b11b42358fe09307118c232845f1fd526060bc84f892ff09642c682a48c07180c393497d896a4f2a4bdc57d25dd25e634b872692ef00940a948bb9176304a4bac6b50d6e1c9a4b9d2d30afa42ba4b5c72327a9259e7c08f9907563e324b1c40502d2258a49fc7f90d750226044893f1efd25969c68dc28f431e844b1d4651ac10a56353859d0529257e2fb88f30c61256e30c90ba92b3252c4aac7190259094e05484a104a5029e05380d682b734d4702815b1dc9254e2d7927292a31714116494f927618aa4a6c0a7277d252e39f86fa92931c6438886ba928b06840cd81d2928724946fe494182a6074a49fcf910772355249ec3cd238a15b248ec91d1f3924ee3fc86f2927312041cf49378b3e331231bc0570b7618da499c8e701b524c608d802e925b043408381d2825307240e78128829b27fc4fd8a0514120534505492b94422d3a494c6330925111600f8444924f047c0a9492585820b1475c410597fa28a40824923983a0bd45fd45e78bce20c2490c49f094627aa48fc765290e1d9a48ec2cd1c65246e46f82a09233180c1f346178bde185a48bc6d909f10f760bc83dd016d0ade15b82c10556387a15bce27056e3cca0c9c21b032524560bd891382ee00ba487c0b307c90ea61d48ff491c323849f947e78fce4d1a486cce3280d022ea50808a921703cc138490984ce3222032c06900ca074a3b9c59d0ee5241e15d9306920b065c0e940d981b2241473584671c85241622784511c99240e07c90ce920312d48ce48ff8162074a47ec5d706221aba47dcb91170e18345ca46bf8d22130c35f48c98b4e0812436c8c910d923e646491f89117232444545bf919216fa447c8c9111d17de46485f691ef23248f348f591922a52479c8c923a123c646488f091df23248fe48ed91922402402c8c910091936464864c91d72324a1e48e79192) (ReplayFast.packedGroup 6 0x58c3bf87810f0e1d5c3f0914b064a0dc45b387310d822e5220cd26b07522e3a011c167078606a43a282e9011209cc0118475083211e42608b8f1682283c58d807b096613c43d88661152a30145e1834f068629fc91c8b6c89e3022432e84f10b1e2f0c1a78731068629fc0b08b6d03d2034c2a9c12b1c1513c65c78553173512ce260874505d200846688643214e32ac2fd8d2902560584398899d178511d601182732562059c0d48063011a011ca4784790982382450e8b40804709cc9588167078606a43a281e70046106435a8475050f0a1c8f644758cba0e1c3a28475050b2f7c14244758112283c5d781df16ca2f0c360843b1c490a16668926d17e60a1444b916f05522f8220cd26b171e283c03d8d7e80471d140d481e70cba0e1c0b383c304e64d2c89a8cf119a2008c0fa8b41141e2ebc58d81df16ca13c42c78bc283eb4a942c28cf119a249b46f28d8b112e0f920b3c1a908ea2dd40b38d61035211d45ba816712c22de41398b3901d218f450181e10786042c259877f0f021ffc4128419270e07d42ab83c9170a2ddc27e8625081d12ce6728b5482cf06a423a8b751b46059c1e18273256212cc6bf84791b0e47b46be845920c653022a9c3831ac912ce13992b108ea2ce40d48167078600849a58f7d00c600bca3980471a9211e437f8e0888eb0f0c626444d83d2034c0884185972a0d3c53a4167835206140b341e78e2e12ca0c2c5530991059e2a983c303520ba4044827308ea1c944b08bcf171236ac5ba8b3b140a2e2c27e90ad03ce052c3f087e50f0206f42268167030a04ac3f18a748e4b0ba40d483c3070e31345ba8a031b4630fa259c7b10e490d361a6834b150911d623a8961285a2dd45bd935d16f111d63a291350d710f0e0d4849524d60f0c217cb8f0966283a1e1c1a9092a49aca478399912a127c25c8a0a835309cc73d893b07862d0458d92191cf6283c1748baf085e0f1417484750d6a39ec5078baf085e2dfc0ef8745070e2d945e188e30112008432e888f0c4a1b0431088f301c238943e4839903d2041c63e81a896cb0ba439883710fc2324c5ae44759cf6283c5d783c7085f052c73d8b7f03be0224010827300e2020c04281630efe1e0440587e106e21c1c3988475178610bc2188bb702f21b4427d836f191243cc71243c3a4320f0c49d874505d22d9435a8ca9140607845bd827316720f141c38c3714e6347c3d890a7152a2de45c2872f0a263cc268fc273078a4ac4010865d25fe337e3678cbf0f924c6c27e88f302563502654c93b189b0ba4a164c37829607849de812f0e0e42625b2c3c707874864041810b021e01c42a1893b0e8a0ba4044827307860efc4b08c4d14062ce45bd8b7903c20d8c0a580e9186e1dfc3c087870eae20948a58167064a4e1c1228b6521e62e12626c73d215a079c95987e509fa20a468e8bd90e021bf4368862511410f0e038893b05d209cc62689610786280c59c8b7b16f2052c61b877f0f0e452437fc21b16a90f0e041810b021e1d1439e90ad03ce4acc1e187e509fa1c6c32e88291a3a1bfc5ec4c4d810601c4174838719a60f0c5018c3f96f607848668b548787020c085810f00421cf485681e725661f9427e88291a3a0f0c5ecd11b270e2a1258dc115143b086c5ae493b892a523c733415b941231144ff408982b602244f147af81a61f22044c15b15961ebc56d8089061e3d223d7c7af02b624ec0ad8acb13c602247368e7b15ae51642889237159e2b74a0f858e9277511c56640898636056c4f182e90f5e24ec56680891ce23e5450e8ac68abb1cf42ae4a1d870e2b2c0ef83690fc2203c3c08149233622dc56984c108f25164229846b1f4124ee0ad82e913c61ebc73d8acb03be0da43f083c5078e0e1c24a84c328b22f6456947af82b62b2c4f187af1c0a3d223d7c31b02b62b2c17489e300e21ebc5668e7119522b1a3d7c15b00e239ec56b89e305d22b2c56384af195108d63d7908682b7056c11a8e651e9108d649d8a1d02b6194c07d944716ea08d4502830b163528763a2815b04e630fc61c8061143924ee0ad82730ca603ec62683a7127608d231bc63719be3a6c11d8d5c99bf08f41208d2a8c6f3d3c744823f1a8508d631b8cdf1aba08d47734cdf848208dc69a46379e9e3d1c6a1859f0c6d31360ad874504e6020c61f8a1d187130fe3a28cfb10b130e661c8e891cee08dc74d4c399a3e08f41178ee6984f12549358a4492d32e0c5098a8310de2f220adc15b06350ebe6ae83af1aa922565028b8f09462e2a0adc2e902b625a444a8b1b84e60864958896101122e245028b751cd62cea4b4c15b04e6225449dd2b107892256a3a9063189913c62788cdf0551056e038815b0e8a0ba4139831524ea2c6c35a88951c9e25a48538661184e259a44ac02104e649d458d81090216043c03887451cf6020c04284c3077e258444a87170f62198437d893b082613f469c8b7f1ab6353409581d092772e6485d93fd1df225dc43f489580e2008432e8cfb1bea225449d892703a620040bc8d9f16fe228c6ad4b1b8e8a0eb458d8cfb0cc1056e0108273092a49ac73983c7075a0f0c0ad92b1011236a20add47520c6511c61c8c3f140a08e40ad4e73892a1d141399275075a19844b4ccfb12d1249e0e3892711e20b6a738c495097249ac56b4e6d892a49ac6658691018d)) (q (ReplayFast.packedGroup 6 0xcfc6f9828703be01ec0a581630efe1e0440587e106e21c1c398932f08ee2eac1c38960829b06a493584c10042008c2a9849524da13f43a4811504e647948b781cd029a077c0fa807b1a8e33c49d041f597162e545c48b87171a1cc421886c50796136c1b841cd8e9245bc8f289611b16079a0e5c741011200843218cab214e1d3c31086cd0d261b6c2a78c0b16e2176c65c41a9822a056c6138e65004650b45e08b8f0327176c7b44167a85a283a0adc7450046517408a802309921af208ac11524da49ac3a48e7b092a12fc732815b1706280c5bd814b0d0e059c43593cb170a225c2998b7d14e610c40eb909682cf052c259415b822a39ec732926b097e12543a4827306ba056c0b388970326077c0d481cb0e6e14641bd83710fba1e1c8a4821b130e2d6a0e5cb4317662ea454181cb177506a68d68749112e49ac4b083bf03cd064e3a4889724d6125450989d71416283439b81d908620dc43f089ff101e22420b3c15b022a39ec732926b097e1254011808904e6073419f818103520a1c0ef814b06e21f843ee878110ca1e1c45b812b271e059c4b4837b0a321a1c636914882cf1d24139864317e64a2c16e415b822a39ec732926b097e125493684fd04e64fac8f2930b032606040f3816703be0dc43f087e50fba1e0443287db100e1e1c0ad837b0a3207d49eb8bb48a33077c9eb8b3e83eb39948a483c5070e07d411c867b0d5d0dee0ef93d71745056e5e48ba9173e2eec88086c5220d0456139837b022a2e0c5018b3916fe12ec0f0815b14e615545c2851922be151c41091ff0dfe1e1c8a48b788a3313f428c858e8a8f2dec5018b7f03c22e0c25d82731672457c2a3882516f2203c4b0838726e9155625d82731672155441287c70dfe493c5aa415b822a280c5bf81e106f62e0c39a84bb04e62ce40ad8b8508762de437f914923821ed22c7d1eb16ed151e5018b7b02962dfc0f08b83097639948af88bf104a20843c0878702c608e48a4415b94062dfc0f08b830e6a12ec1398b390042056c8ff8b790dfe45243da88290ab2443c27e87af16ed056e5018b7f03c22e0c7328b7b0d0e335a08ac37b1cca056ca16811489b3491c0af41159cca09cc5e08b41141e045439b81df23fe0dc45d287dd0c7a03a43c38a1d04c9107650a8517140d056e73282730c8247fc0ad8bc11682283c5ae8ba504361ecc927415ba15a1f743c3841d0976056c4fd441d96862d8410d8e5686f7008c010837b083a280c5bf8b7b0296151c26c8a730b1e154c5c2458f8e5e4ef22a3c2f916a913660108553170a0dec5bd814b094607843a2802104e64e1c4128781101e507c0b1866100e20f141c392b108ee5134341914519bd10760118089004213641798547083a154e6758958883b2f5c20e873d215a1f944148bd885e70c2c17989fe8a8f1364011837b004209cc2a3843b0aa62d045d78b5d174a086c3d992548aa742b495987dd09fa1e1c3e480d30a222cf45cb8c4516b1151e26c802306f609cc2788b41141e2ebc5e18b5d03be1cc410d933b06e113c601092b309fa1f2406993aa89b3008c1bd88768047008c18d44b390261e14929843116fa4c2c53981d7120111d650a8343140110769cf8bc287870d0c5b6428794f60d3c5da4285826e04e401741f599ea058c0a58b3f175a0f2c20e41e78e9233443218bf3214e51e451841cd9ada0224038819303530cfc0ef818106e21f843c0816302962ecc53d93e91769064e93583bf12c20214041810b00e207b46b6802104e64fac98581d10256059c0b081818e6e1cc45e4416786ba282c4fd8a131412285450685470d0e1cdc31e86c510c104566b6827317822d045078baf022a1cdc0ef868706e21f843ee880f10ca1e1c9ba8c6d070e45244b08ba4822b2f045078baf0e6e077c0a591a48047059c0d4874500462dfc5ba926b098204546b082732562079c1428286822b008c0b38b7f24d613045bd8273167206a45ba874501124d2c7be81f512c22de431e83891ff604545c28897235a0f845be93dd087e10c47f9411585d21b8c372819316a9008e0b383c303520ba40448023022a07340c084c1171e283c03d84f10f624d6454a8bc30dd2361a0e6c1150d22008c0b383c30e8a0ba4044802104e601c4087810b291e13045a08a0f163607345e188e30cba223c31086c111e603847128d1d083301841c041cd869e1cc41a18a7f02c2154c5b64115804625840b383c303521d14139811503021ad426484190f622a546b081cc883349b44b08745011209cc32e8d61039a14cc3608c0a839b0ba459d8a0517162e246f98b9503be052c8b78731171a0dc426c868b16ad06069358bcf171d0456011896102ce06a43a2808904e6042c9a58419099249b408a87b10cc22a5430081810a464c1420641cb81d2052c0c84181a7fa42ec52e8ce3247214fa08ac273011206a41e18167004625840388419099249b435a8f7d26960424085810f0e8a0ba4010865d19f611d47fd81cd0396188c8f285231c9a045436d92750701045621f8181022a250219fca15069e275a0e6ccfb0cba49b47be88970a6623cc21f8e4d022b04546ff81b083974d2c9158cfb1efa1b9c0e58e4d0a7e338c667833e83971b9c8b781cb034a1e241b281b1070629720e5c1cb039a05cc4ed447586ba2cec5028b8b1712077c2a3814b01d2) (ReplayFast.packedGroup 6 0x1466017811f823e1462229c02312c218ba19fc045032e067447c40d9867e036423584528f931f244d54991959a2e4c2eb8b90931f263c4c883f507f638fa504c5a1238e081a4ffcadf285a2b9a2ffcb4713fa0c2c5624305969e0c1457085d717cd0c162ed8ae885ff17fc1f242ed860a0bfc1768a2493533a7c1e88dae8f8b148c65d4603a69a26a43e245ff8bfe180a4c3c53b082510fe270843e87e737441f98fbe8b1f4d144f1454f9fa2261c80443018a9e0c042c78bda93f733c4952864b02d12186430927293df1c7c0b48fb493c337f44edceb908da3a7a4d8c2cd250526be976862e85f30be464446f18de236ca3e4c5db0f9230924d5c7c9160d26a69a68e6f08d2410a4cfc73f127d06160c28b74933b1cfc37e49999f2e37a40c48e5c8d5f48d4357498787de37aa4c2d4b119310f861f183e10b1a221a4c1c723281d25ae7e78e5d08da40b24b4ceed1b6a0fbc77b49618e4623ca4add0fb06fd24ee9fe8c9d0e4d2496273840c85e70bcc71d490194220e661858ad8850f0a1c1cc8a4a85f348d430c42f385e62d5417c8a0291eb0124a41808686f718141bd825891c705cc1a648d5a26e252a463ca07173a2d649c48b9a917f284424e8bb0915b1c6438886b8912f10344cc84128d071a0c2094895889e40da449c9ef15de0bd457f44198042021c20c85969123224c51e48618e7e28b2315c57f0c55076e0ed8a5890a722b455f85db14cd076e56b8add03b62b22410c4ed09c6102a3e4c5d90baa2c223e2cfef08d63f9a3dac01722111ece7d38e3708d63e8a3d7c2c919011e1616388c683a300840e8472583be1c923abc46513091d3e30d899e81d7008c4b540cb81d6032a14dc6d705351d063a188968df3008437c4435880610d2198c6730661122603584888e7b188430d80210b2d1cd610c88d4838b07cc0e2472589364f5a38bc17728651c3631c870c8dff1ccc8a841b7896a06da2efc2390bbd1b9638192b08dc72e6ca168b768d9b06840cd888a8d5f0fa44ad46ada1263daa31ec45b0c791a4e34989831bed1a4e7f08fe508d63912341c6ad081918f623089aa8c03249493743e787ce10322c7c30b143d15568038de907de3f3a229c45313623f7a2a9c30d0616293a2a7c30115c1151e7b58f5307ee3d9a299cb19267a2bf228cc12303a50d261a48abc85370a6c19b44f180421f1226dc7450d750d2654b83488967321c23a43458966136c5ee83451805136e546834b17a912ce5518a8d153112ae69983368877076421d4475965a27cc582886f14c910ee39891b480fb3e9474b8d5900fa3e3a217c8230a71107651b84a718410ef64f084a715710e662538c4086f70cbc16d40bd9fc63f946ea8ea30b3a02f21a8c3511a1e0fb468c435187f60fbc6bd434d8162096a1a4cbff153e0d2460d433f9e0626bc89480d880df18cc23c806e864b236447a4287947e127c25c8a4884e7283c5e0830f16fd086e4d48726828b2d440a28b4683eb11d450141e7869a0d445c241db8692076a074ca03141e11d407441cd94ea2e545c7937f16e9072e0279162837b2e3ca168b74835302cc1f041938192033c01741919ad24cac6b94181867e280a0b0c4e30a6d05760a88816822b22541cc8115141d03a620e9164811312ac217402380462b1c1398ac306c62b2c04489e303be0bd40a4815d24da49ac3a4849502c22b7444b853315aa29641a0834b032204bc5648ac501d222dc3918ad10efe1b044b0880b08fe06d45694161a4d612543a481ed0292008c56582f503be0224010834f0e620d0c52c8371159245bc3f0836502e62b543c0880f036a22dc569812b1c16214c0648633125905760118ac713c6052456582f503be2b5c39e90ad0fca1f743c3815d02c24ef452c416184e6008c561808908762b448a581bd048a0c941de415d80462b5c56389e315960bd40b0815d159905860118acb15ba42b43f2882903be39c49c3415d80462b2c0448add069e296456b8ac713c60bd425784f082b70bfc1868b4e829b0d0462a4145869e29ba08ac399094e2eba011c273022a053459c8b7502b61d240c08a7300462de40a28b85112e46b49ee8160828b280c6d18273167205745c1872b028905760eb926b04e62ce4260815d16f5008e0ad874924da04540118cd10436429c6f28897039906060ad8749029a04541398b3923ca45bc0f393dd16f2058637f91cc82b7053408a8b75004600840ad85531cca064c5c1415b829a280c5bf811516ea09cc59c8b850e5e056c5c18145828a2d520a6c115004606a4936926b0e9205347328161112e14cc8d684cd039607d40c0807b1a8e0224085934b07c24e8426a8e2d08fe29dc360943e8303077c93685330e92225c935849506ba09cc59d8a7517122e34074819102922d5a0b0c14d1cca06a49358495022a02240c08161067e077c1b887e10f02061403d8163029225a42ed8c610cf62d8a10dc74903da49ac9368cd112c2429c6f285fb0c620aa497885af26a2125c6234161829a060473281a924d612540f681150046022413991e503ce07d40ef83710fc21f743c08787043601ec0b081630256051c6a3810b02122a7446d84d514b9086e59d8b892292086c5ab41f59426064c50241e78e9245bc8f28cd1214e07360f3934b1461053617981a924d6130401080890046154c24a8115029a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1394277840a83eb104c20684e71231000618a8001011e043c0848f7d069207d486d87470982456c4a083810002023c08781091efa436c26089410b621254011827702164d2c76b82e900e2235419889750c9225bc3dd868307c634cc85d813c83eb0d24000808f0046043c0858f7d26963b5c174807103ea0b6c3c48e4d0332104c14141f586920004047802302163df4174807105a223540fa8c0905070ff4128c8c7170d07d6000808f26963df40858109021e008c13b834905a223541c98413081a262c29d83d509d207d449c837e83eb0004047802304ee0d24085934b1efa042408782d111aa0e4c209898b04a2103429d84e91282121c0e981470d220f6c1f482a71dae0ba4038848b092a1adc2d882830c9a165c4b38c4316de07d49b28e24890f1a44184826f12ea122a1c9ce0b198a4c6c0d685870b1a3024882825907ce193c13843498002023c01182771efa4d2c17485550c5e10a42438cbb0f8a436c3a383930a62110c24a8e4d069237ca2aac08f021e04247be934b1dae1c8c2aa82db0f124a6c726827102e64b0a2aac73f226e2014469872704e21a441968940890f0004047802304ee043c0858f7d26963b5c317848705b6011c3c48e4d005e05d40cc8063246a0872243c001011e008c214862f238609dc087810b1efa4d2c1688cc5054a121c98b870322f61004a0380d8890f18bc13b82e9246a315c36e8ce304d625d41d481cd81120732214c58d0c5510666198c0f069e2aa21fccc170bae30521f9ca2316550f8658b8afb06862bda1eece07224e392422a8e6885070a0c59b439380c6456c26089fb0746100464e85be87030b6c0cc8e4c86933fec600846d151d0d165ce8b77140e29dc39d8878817b21fc704892501790cfe3778efe8003000418a428b85925052074c91d1d29000618d800101d2486413f400180020c6a141c87f1c1228f405e42338aaa0fe41f940bd9bf63822000c0bd0002069626283c0800303a405e81a505161d140008275072a19143a78381222e0b6a000c28b0e8a0a0c34c82a701d2313c05e83a705d209d41ca88c30552097491a864519460f048828975092a17e431885990dc62ccc2a78969289208cc00041a581d21ed40d288d5226e0a2c30d8621136a09d20d2c0bd01d20a0c168828b088203643da8c4f192e150429b86cd034a070c867833f0c320f8219fcc95233e1b541524283867e0a0c07487b5189e02f4145874504ea0e5491a86450c46187440288df10c61064022821c867f0a0c16883e9054e03a462780bd074e0f0435b86b504fe09d41ca825d0802223c1bd89e119022152141c28301d2313c05e82db222a0a2c885833f072600841e08413043a102c35a888f0c46218c7fe827521d21b62141c0e905050a2e074827e85070b6c8858047033e066447c42438d221c8c39f93ad0e4d05ee12185d70f4621a43584141896a27c2074c31501d20c6a09ecba116ee0a2c5cc40e9810a020c08780e900420424141802f0162074c05e892709860f02074c0850106043c084810b01d20744468814106360084041808501d22004085810f03a20424468802f016e02f438783c081d30c5418d8109021e0a0c1a2808501d22354a3340e99cf60424087828302160d14042808301d2130c387813d081a0b6c604844101b103a673d8109021e0a0c05e810b068a021404183dd027a0b6c07486910cee221c9bd40e980420a0c01782e900e22504243817b01d221dc923842906921b22207c585220a16221eec021050600bc09e82db07ba501c29d94b7090e103a51ec679124b37fc758487f9c023a7a1a2c345010a020c0878109021602f401081d110020c6c1e084c311e11c3e2618486868b0214041810f0212008c05e8021068a111c2fe827704d60c6c73d83c10702130c35a8975129e15fc4ca870f0c5e23cc36992c310c3480406c470f8212043c18d86b502161c3a1a2c34506351bf6a0382da8cff008c31743459cf6042401180bd043e19fc317873f07821ad41a285f70dfa18b438d857b220a09c233fce7b010a020c0878109021619fc26186b50e1f0c540108283090e4f9c017840b10fe258429d467f817a0f0233bd4b718a219d416d8314868b1254304802309fa15044b0853911e604fc6718635182219fc5528344890f00841418d09005d0e5613a916d04fd094629d89251811087e0118276817b0c541df831b017a32bc13f831b06120efc1d680bd195e0424087808504ee09c41df83ad043e22b42d88063050600bc12880b10ff225040e98395090e165c33b82d106fd0a0e468811f05b502f618a831b147a39ec04283bf074e0eb418481090046008413b82710bfa21840318109021e0c241d6802304ee09c42fe8a3f07d222b4153810b01f600842cc857f0c4e1c3c16d88d1005e024c05a824f016227bc47888ed090e48040c18283017a29240fa84af17860f0c5bf4a4994923e2a141c2831be1112e2258dd2949311842258f828e1f047c3874a3f915a008c31789af0e7e1bf434889ef1f6a4bc44938c46947b018c88a831b077e09fc18a948f077e33fa51bca371bae06346ce4a37831e06247234a2599321c0a42acfd51f7e3c4c42a8e4087f30fe473a4a1da96214ea507c1c729592836381913894172f344a14647884e528432392f082f305e427d48c3808a230a4d5d2390549) (ReplayFast.packedGroup 6 0xbea48bcd0102ea245a547c58704592a362368c0092d3005c9ad441592d21054755859d1d4d29ae1b289ad12e9299e1b2829c94c3170c8ee4a5d8cce0ae452dcbcb040920ce0e1907488bb30b46178c31181e2c3422e8c2880370084419801a94a71d0c8ad4a4b9c82397c1dc8d20949306340c78da085670acc7198f9d05763cda26fc13909bd28fe39986589433239450c4a3d85a252c212dc8db04b50d360d590f10699283650683c493bf258437b821a8d4b1a94340495d8882264c16d48a19446163a2e0c8a112b903de213842501ee170248bd0ff1a02161c48b44b988f2110224fc47922710ace1598e1f05963d12159c2b3056a398a1dbd3ff076e0ed41dd8d64876f3f441db8d82877b0ef425c849f13bd28d68188fd50772361a286c7130a190e6e1cd86949447067c0cc81d2943b1bd43389122943344442718a531325282e6c788da93f702dc31949f18b562f2c10549e58d4a51224c3c4790dc5196e32d826292d310542d585a11fdd113e4b4844f130d278611f88949397364c4b4823f115d265e26284c1073d264e47290fe9317492c597496ba5be25aa1a3c3470a42147c58f434794d61474530433d867a0d1a4c3cea11d5525ae7ed84511fdd126619b8499066925a67608ebb1d4922be8218fe708aa40e22adc55b1f5522566a88d6708a235c219ec33d112a119c4574895867a22547f2492b92562fa427f8bea8893338ca038968868f36241a38feb089240ea4b4c337066a19c49b149679fce37e41f7901492bb2ad4283851f157524ee80e902d08aa3f3a49bc1e11a45040e57889f316522c140a4810289eb05d427a493585a20c52495c5110a0e2fb2227c467089e3af2390c03d1b5d086e38c871f0e42086a487c5fb121d243691a830901f122be2288fd68517243494c40e981d20a2c75c82cb1bf91eee65182328db30c241e045538aa6307418886d88c271eec30948059aee36dc7de83b31fdd0cbe302832f115e2012079c0f3043d249e6068b18924b264c4cb8e351bb924867a984551ec524764e680bb14fd0b162f785ed1e190ab615682c5055e3862156ce3d055a3ce248cd2990dba501a070c0e10df5244e8cd8b0091ff2b7c5758a5b126a2b9247bc515256502b605688fe91eb005c99348d591ce482a463cca7170d230e348935e91772ddc5038a7717424fa45cf489188fe16c243cd0f3181636fa43bc47b11ed21a682f908690c743ec5b4459f85e6167a397cb85285a2f0a2cfc6532886167a072c72f12ba039242ad4b10a6d20060d191968fa3271ca1689cc815f02bc1f247bba0fe0e123d1c0af03a51dde67181da8e1f237c16c459f843e09747b48f531daa351c2cf85de8db7172436d46ff856a0b2c70b442d870a10b449b439580460e52377cacb285a2b5a372cf530cf23a2a20ec8bb083a12e424f8a348dc7239421e46d98aa628ca181c2d714320b720adc15b15f62b841818b148dab0ef455646b1a52e081a356c6ad1ea5192626a8b86890f1ac4243827f21b61ac41e384b110e61922366c5d917891ac61e3802313921ac466582f30d22353c6a28d4b076a281424e8b8a8d63008c1e386b08d932b6456e860d159d1ac64e488730962352a357c9cb159e01d4503467783da36c2326d3b91ec918f620380dc860f1d248b6415b82b6305c1838bda890f1af4243863c8c93352c7ba8f570772264231ec8731ec918ae5cb9347229a1bfa07cc64f01f209c22ffcb0f124212e42538b208453099c11445b18e4e16fc34b458f8026522a2c4c21f04fe03bc13845558b3e16947bd411984ea045e9e192010232045c496920a8a8307a4088453d823e0a9227cc0a901bd13be03a81dd0eed12466c7849089171b9489c44878d7a1aca217cf691a8e08fc74543e785923d221f1d27d1d050f6e5a78ae713ca1f9c56f43938b7620ba1c0c7d102d10d261848d8f27350d1607793a885db048c19d428792560c147ba4251823e0a8a0ddc5ff05da163a09ec2871799022e63b8f5280030c6c09e800121060b3c8318cfb05d20eb40dd808b04a2436c04742519cf623d20ddc10b0375022e67d8049115a252c89683ad043e0d9c971857d03f20944047934b28e60424087806300be09c446b83a901164e6c35783e71415094645683ad043e0944084810f010609c40e883450a820e0412c83491ffa02c427c43818672093c4894345881a104c50e8ffc84a30eb40ddd49104fd04f618d80012912087c91a849506ce4b8c2bf857d0092418c67d82e900e21adc35a839522da042c084810f0376094426284c122b64d2c7be8941127642ec1a2915702e604f2128c3950216087c8b6923500e20e049a583e3217609421c0c10f0212042c1b38083098607444ca80d9085e30220ddc0010d6e33ec1ca810b2912087c91a92e30afa06ec262934b0d0506ee35b80012912087c1b392e30afa33ec1ca9235021e06ec9a5947307ce235a0ddc00119f6104c27e840d0792012435b8395021e042410f916d291248d4841849506ce0b3c971857d20c607e41748083098607445f78941004a07d44a58339037630421a4c1d1232a0d2429e83fd156a25aa1a4d195130d06ee54d8abd06924acc9b881bb24422a821a4c071157a0e3495991af11210cc604d8f208003000413ac367043f087c13a4287874e0a1a141c63d0d250006000831a84ef)) (q (ReplayFast.packedGroup 6 0x57e56d8ad713c612ec0f0914102bd29a60d181168c57008c5cf8b9d140e2b3c3158b9a94b717bc126492991e6102a438c5ab14b506ce0d88c6b190606cc64d47538d2224a2307c8f314a515e62d187bd0ea61ee4422857910b6183c404c5cb0d01040e64381028f1b1d7407f46db811e121a318c67b10124e1a1b9c03510e10aee15d931486670d9c01085af0bfa4abc8c690f919f60b3c00a8017258652c455680230c8a066418d86990e8a28b43fc8a6b136a08a436086db0b0e0ccc89f8631155e074c1b9856108862a8a1b9c3e90b66161c00b81ef26ce4c0c5588a3506e634a41ee878d14d12ac61b98acc955f1204035443b830a29d45ca843b16e92ab613f918d21f2005496182cf0b5e49cc87e81c9037e1b4c6528cfb2842267418d469588f21a52555c31b15820a92225c07702cd0a3e147844b1bb908861108e029347126c4d188ae9547272424d491392262bb23f3cb0725662ca22facacb15b6278c3f38ad685370a6c7f88fc71c963d0478e83790bea0c84365483f80fe20fc6464a958fc230d499c8bf886832dbc7128d2306810fe6069811684433b745b78b710baa08820d5c1e9035604dc09c83f881c300843a180e094cf008497688ad111a252a1c0c62d0bf60e02290c4150a42299c33c8e7700ae34aa4fecb4716a227f491b8b4a94cf511c29087610cf234aa290ca671d250646290819094cf3b7c9f88d52805b07a401641538046054c5e2406f80de00ba0a9c02317022d7c5088bc70d12077c33d8c5e80d701ac0a94a5f804a0a649614a0f941e236a517ca95169d28869e68b8093ff132c94984d092cf11f44ca4697a53e2e12336c1891bb5111622283a48b8716ec1114485890a170c33686968ed31da443f4855a54a0ea2278d22910a90fe62788a2287e70fe41f98b368df71d0c37d444b9be2112a2cad4691d3d0d461a885948a672be4299471785321c5a460cf6b1b862304745422192ce378c11047c98da6252a1f9c7c907f20fca429c85314be2ac42eb8aae8a43148428a8513150926467a58f5108aa3d1a4bfc1fb00da00ba290cbc30a4229fa4b5cd85048240ba366c2d71d061b32499c5af1949207e40f8cc28d9b0bac4ff434196f229e41a08b6a816302c408f832d12fd143e10d849285370a6c7f785a31fd90a6e2cd859d1fe1079e837829a828b079c0a242b7981643f40c2402b856e00aa274c50f13224edc36641a989d206a22edccdb04e203e49d945978b4216742cd8ec687f3176ca1683f885370a6c2cb4111926604421fcc7c907f1176e2ed896b145d176e2ed85d7187524ce077821e87e750b41f9450f95b64edc56643bb926629621d8d24d0a1d0ebe1d783bb07623e424b5c5d9187925763c0880f232249949ba493395ba146c56b491b96aa4acc5ae479d84723bd231fc03d1a09177e1fb83ed1ca516566b78d6307ea343210ac0dd034224ca104ca671235076e13a8a20833f2d1c9598b4a83330c5413f831b00020f1c1e284c3098a1adc1d38199033e0a9c34c865304ea19740ed821513261054227849b006a25ac10442158cba09d44ae80d883b70c6c00083c7074e0f1426184c50d6e0c240cc91ed033f09fc87c80170b5e0854010863f04ea26ec06c419983321bd413f861b0c4226d410f41998d6e1ad434c827f0612125400086090042194c3ce8415033e09d410f865d111e09742ca85df033214ec85481da8bbf0f7470485df1a51067e0008a4883331f7c0cc819f10da137a3cec6530612000401085af042a43e431f801704ea087c4dd825d06e634a41ee8e0925961e742b6463fa1f20b3c009863e817b02f45624aa191ea4f0a1b9cd2906e60f7231fc63f08f2334a519c37506ee3eba513ca2714651aa668b86de87cf1aa41f38b4e92d71e4c3a8856d115f25ac4574a1d846e3ad2217c42f143a360c11e8d2e943b090411d8eb4903f47a46c8823d1a6104a6138812912150d9650e8aa31d060d9446f458b903e168496043e387c618020bec58b02f92386470889c92472a844914a1da45e18023b9c2370ee50a0e24a828280374ab400d49838046260a392c30f0e490e6e325839a92c717e450e48c38e8e230a498c1ff126101be009806e8f430e9c3d046d7874e258a255c6d7095515369468ab282fb16140be45298a521532553c4a9154d1b2e15d86ca955305fc674450f97862edc2878a7e922f245c2bf90fe954b18040a18e82954718049968e8295430c3c5f84a9f8b8e0f124fdc1c7039e27ea198c18b031e06346cd42ed81320cc214fc2a105da0a7a4ccc38f07890bee17d89988317388c7a6818b1b7d27867438f5a836f2ddc53b8edd173e06dc50349cb889e272c4f0896a82cf059c5014a9d81762b3a54dca4907890cbe1978726944b289407c48918dee1bd444888f295330054915490f8e861494a5147a3921e1e8c5184a9796c2284c8d88bc0952b27f45a587e7168d1dce3538772924324847b64a4190e62da2517cc49285a309210dc71304350f9e1f391f5057e0b0c74a48cf87820f1c03191148d535044354941287cf47d41f38e8a8d531aa435590308dab28bc7e8449b912a364a156c2ad148105060a08b23093a27da0a0c49b0281195e2eb8656884b142c46743918722192c21244a3a4724f8a1dec3bd0daa2aac25189dc94930c248f640f78e064ac407b42fb9492) (ReplayFast.packedGroup 6 0x3c2c2d0803b00b6026410387a70f221e4c130874d20b61d448529079082e1efc90787cd147d05ee179810b2392051c179810b021e042407d83a71ed63b547ae8cb71b863da4785859b03e616ec1bb805b013217bc0bd80c1123e1d9c3a6882f214a198c21b8471132a3d8a0bdc03d1ea505be24b81b282bf1c6c2c441478046111c0a34153922a43ca0a3c1d10216020c0878bf724ee0bcc0848085044e08b448685c50db2051c25f81532392057c8ab874314a646b446984fd0da606da0afc22d24ee057c2af88d302fa074c4a088f112ee05bc0fa88ba82bf347420988ba82a7008c30791c2828f020c11685c50b0e042c1138109081e243489681d1021e2fdc93b81fb05e60214011814723863174479840b17de43cc32083030ee1051e36c84950216020c1138109081e24340e89277043207ec179810f010a01c48e4862b0826103427e8bef1236074c0a387ab0256321454b815f0a6a1a240bd81528f570bcc5144771a09628ba320c22d0b0e14f20e8c083151e44b4320808528fa1904011844724ee042c0878109010602140e888d1129226ac16b46418106021466a87ab0ee249dc085810f021202144778641028a27f23b8d2770ee11eae087927702120214153908311de18023c1c4c30e551dc639f895513651dbe5838b05126e2bfa3adcf931f0211547ce47338dd2193a314c99f0c5108ae004805304960974115472b92ee02b226ec2dd07930b5c02581a328550a3e3a4802109620a3c310861b14590a3e258828f05521b9c3a49075038643dc29f84e1294a0ea40c2948f21fe407a147c2a900461d2487b863d09ba0a3c42a83b6851f231c14743a987920ea238fc2cf041d1c1e0c480268dff018497046b18b4208fc84a83b311791a1e2d0823f076601641b9468584ba087a330c4790915196e95b82d8866700541994657805a009a199c3332455193e54883210f561f641ab463f870a219c31f42ad855a1bfc79a8e2e8c8307a4042808303a1177e1908a1a8463015c11883728b27023c2cf454585d614965228c228a0319042658f6489df01dc4e143f18b4e1ac21f5c3eb0bbe391c1f88e3e897738741f68e1a891b259c0e942ef90960bba0aec02102ba4152237c03b2552473a218d285109620ea147c28f284d10ae0249170884f05ac8a9441b83462fea1e5c4e306490f2698b83b68373008c047402793ae0f24013821e834b1aec330868d0d1e1be2013c1b9137a29cc0ef802714f6052c52c830b034a29d425392230efe1e0c3c0880b0eb61f84342837114f21c1ca049234834b06e44de8a5900ea29cc18581df004e29ec0a583cb02c61dfc3c0880b0fc20dc4383873708ee2a0c1c381a48797009c24e8a7a837329cc0ef802714f6008c540873b14b20c2c13187e10f0221940808a751cf6285c54141018296129c5894027804e2334541402782022a043a48026820304045394027837229d425f9259137a009c1e58a7914e61cdc073859314b1040601381b914ea0f2c53c84bf0836040453b43cb897e0e3c85188330855040618781df0c720f2c0808a85292626f220dca710d1229cc18782630fc221940dc8a75097e346c4be8a84879718e443d41b9879606e44de43cb897a008c54085d514e60786187865a837329cc0ee8077097a1cdc187941b24bd009e0dc8a7503c22a0c1e58a810046190c4de8a7913ae01dc0ee908b0ee21e040138a708797078454181b914ea175431a89d714e6077c187828886c7039c84585010edd07864eb81e1150206e453a87150e3e1aec52c800104f7176403d8d8283c309ec53f81b914ea18d401186430c8a26f453c8a6d01ce275c03b81dd21161dbc3ff88b5083629ec1c384c1273607048ca41b98e2a18d44eb83c903c229e42a4836307962a0439984b508de2a1433d848d137a496425f842714f613f40dc8a7d0a4629dc306865910a2219447e8a5883731a1c362843124a620344078819106e06e4892448d93ae0f240f08a7906c60f2c54084ef14b111be4eb83c908de26f42468a770a5e109a237c36313ae0f2438a92590e4612fc3a0842714de4e3c53d8a7d09fa11ba246c9d7079218d40f08a7906c60f2c5408a730203039c0ee830f280636343f28775100e4cfc08043cb93ae0f241b184b5084e0f2c2928a850cf6123453d84bf204d123633d872b004626f40ee8a59062201d455343cb93ae0f240f08a79091a29dc1b184b50c8a29b453e8ef9079646a48028803097e203c5a98a7a891b275c1e484270a5e275c1b184b5150a19ec5398023137a07741878c5f0d1229c2213c36313ae0f2438a856314e612fc3928a7a86c72a0c4eb9383079107861b181e087930f2453f41e183c229fc13dc3c913ad078638a89d70c862a0453d863504f62a0c3998687095212ec4de915b01e229642eb83112802195c246886b070e204c213925303c210c453b8a7d0c1a149454244bb8e6612ea13dc6430c9e09ea25dc88514b10d8e1c78362879329641e4830b14e50f26257942d14e507860f08a83083e275c1b18a7b0e4a29ca1b1c7150e3e12fc9ab41e18c9e190c0f08a7504f739ec13d41e18c9e190c38a81e122b609ea0f0c643150214bc542872d07aa29f436284fd0a8a107c3278a6d06c618d40f083a90fb6130441c8a7b0d1629c20f0c52f07522a142608a7b07920f5453e86c523c5))) (q (q (ReplayFast.packedGroup 6 0x1bd4a058ffd0316125452982330a6503e60a8821f092a016c09d860917ae09ac1338ffd02d20d04961801521f203e4a3a4151843e04eca0580f90ced04ee10f836704d6099c03780f90da604ec2fe81fd12ea51342d7899e8277087c07c831b04ce21cca284117934a132a07cccfb0056087c9a592c30002016c1b3810f1efa02f416e82670376485a05ec1fd02a204ea037c21f04ce0d9c02d81fd12a601bc01580012696043c7be92c3017a30e40a2815105b902f610f806f00563df4087934b017a10a4317895304d60d9c02d84950c12045c1dd80f8822f4b0c00081fd028a045c0a8c2d7065a1e2207ccbd701f22fd4259411782a2051207cc0b316162c1407c917b160501be05e8953043e099c02d806f23da0eea037c06f043e099c12e80fb1df640a47e792d71b0101be05e862f07d210a44a9821f04ce09ac02d8609080e100436381170a7601bc09f92012586467c51e927b289a0f149ce406f84ce0144077849503fa054c127919f2962049c037844082a72f5c07d8341288e51d4074852082a30b7416d8a5f1555045e200840700564d2c961802b269600040a88c571c9a1c440bf919f05ba06ba05ec4290c5e254c10f826704d603bc1b3805b03da045ca10855f0a4600ac00081531c9a180416e80bc822f254c10f836700b632ec12b8677022e0c6c12dc8731451095e65d802b0002393430082dd03760c140a28f4e8317502c51c40ed88f21112056c3310316371c0c48e2a80b717f40fe81e901da4a1c056922d11c6095c8dd93a92636074c00a801d21ea43c445384530906016a056c25b01de03b4943915703d217f40fe924101a6502c05480cf0da6217c46d8633133a02b4267425b81da14d465285af113e03bc943825b2816033c4a2894d21fa4c7c52f84dd0e462aaa12dc0ed22ae1bdc0a881f381de1502081d44d016607cc0818c871ee507ce9598af30e1a224a0a8c02b0002269a076c0ed03d217f431784292386034c92080d301de07a40fe853128421004015870326963df426884c9262e4b0c9818753008e283a076c1e90bfa48b4076834d0c5e17f489f942081db03b40a8862f245614c491981f282a3149c46540ed80562a642fe84c9064a07a400e80ed02a2096a192c02b01190bee3a184bf12f10ae615e8678853b112c3e842818c9605a41c8808e84c31d0c4798568846b0fec2d2823484ab0a9c18e425180b24ae493f42278b76162a0ffcd111aca0fbc6bc41f585f6009a0f9d1850152102a07cc6c50a0632ca033ccdb01f2019c2ed41379542087c1078137033a065c010827503e61e240fa41fb83f627847bc41fb83f63dbc22a8f5883f73a1c2288f5483eb008410782d504ea065c0ce804b026e07cc01780650b3e09fa0f9c0a90042083c0ce8275032e1f7c0e981f304e242bc2bd8d8e83e702a4010820f0fbe09bc0be41d183461c020d9c1a30c7905f613f821f0c8a09c20bdc8a30a122f0a0b7c72d0e760d520afc1ed0796159a0a9c3250886043c4b441479fba3fc422c8e4a816b16bc32d82108167008c3b789e8815b041c08687c300560f142f2886c810b008c1c0402b800200aa041c66d1c95016e26f8c8480570214041802b19f6016c179810b074e370c7b48f331eba3a2c1df803b1eca3db415c89e4810b051c1798ed48107016c1798f33070e00ac67d805b028e0bcc085810f0212020c04283a7015a09d405984d5242e3a0c37240b38bfa07f405a8c891ffa0be401792350802236465840ad85e63c2c1798f49005633ec0a382f30642485c02d81470046057c19b8ac880570bcc0858dc305e6016c0418085074e047c0878109021602b40fe80b3012600bc04d815311a2472401582d9210500ae745802b1901054e9638cb4823f0bcc7a940b3a39203ec05940ada39203ec05680b381663d4a056c0991e15016e179810b021e0424041808501f60e9c0ff80ad00b605f40a98093005e047c63580991935054e8e48f531b8602ce2aa920680b7016c17980ad077e020c042816f016602de381821e816707fc084810f04ea047c01780930216472407d80b3074a071c2bd8587016e4b8c0a98251054e23020b7c08503fe020c084810f05e609d408f802f00b602b4085840d23920efc0a3838f016627ec13a810f02122b3c0a9853d0afe4b8c90b40b383fe074c48a853d2532161c337848f074902b6059805b03fe051c085810f0212020c0428275023e00bc0568915016e054e127821e815b07fc084810f023e00bc085802302f617f405682550e0609ac24481b311e6102c44f82a48167054c67d81ff028e0bcc085810f0212020c04280fb02fa05bc08f802f0166008c0af833b02f506ce21482a482f7047c01185890a7a0a742bf80ea82a707fc0a382f30216043c0848083010a008c1f48cb709aa05f40bd857f0c5e16240a9872304a105ee01190b480b70bcc085810f0212020c042805b02fa135402d814705e6042c041808502f6370c7b58109021e05f407d8f61013606cc0e58a28836f11b471341b39d16485c01d92951d1905f60ff92c7016a14620bdc3c100b602140ff80830212043c13a811f005e1e0c02d82f304ea0f040bd8cfb028e0e9c26584711d163b544ab8f5c82f702140ff80830212043c08f802f097e1caa02dc3a702160bcc0a3828102f6182467d8e8b1daa485c7ae8dc31ed2) (ReplayFast.packedGroup 6 0x41020f3c7b308ca117c7d5417f9e7e3f947e183051e2d012602480632556040e0158086810b02140028cfb1aca03ae2368d86810b0e048a2808500e20b54016408582fe06648a28103004603ac2d781f921f2004c16781e7130601c413a858912a2114c01185af0c5a17ec0fc889f010a0f141e38233093e3b743ad417f8766451487c801303f20b3c2d7810301d60cdc0bf807104fe18b42fd85f918ba18bc9e882750b12254422987270de6323c110417f81d645142d781f902060ecc87c80131392317431793d104ea16244a884530de605fa1d9c023139103ae075802307010d9e2c4834186120f12075c5af070207e48a2810321f200540098071043e243436780eb0b120c6c1b3822d265214a48e1400580020b546908005020645142d7834121f2004c1b38381833227221b3c275004603ac2c4822d12a2317449491c2868300142d7831b00020b5473181f921f2040c10f83411496243400a8ca3265210046719367181638c42338e38868309d42fd80010332008c075894f153e162202cc3b300b220fa002c2d5000908564a6892d042900160028e6083cf447c8e181e6866f447c15481e682ff008c075862f0c5a294c2fd816904661172003c97b215d001616a8e6302fe118472d833702fe0b547318341000e115423383fb000a0b3c1538e5d1cb2387c23c8427087e384c09087171ff90cde0bf800707f600141a082d51cc60b3c1538e1f084e0c947094007800e0b546d043259ffa3224a58898c81c73264a588ffc800b0b54728817f05aa398c30483410dd2001c4c780e30b46319442487f1064a0014525863e800b0b5473183410dd217b463d8609000e263c1539489151a0e048398005007a3692192ce6308c246620bfc2d51c81038e27e8467082206b43808a37156d001e19b804d05aa398c1a086e90b460b3c153800702fe0c9425d81f70cce038c05489a1215e037c011857d03064bbc18f922906ae2b744978bc70faa182c2e640e38cce1ba42d182a706ce38fc707883d06420ea4071884310b62024a35436787da39420bfc00706ce13f419b82d51cc60d0437485a3059e0a9c0bf841707a6109c1c043d398ea383470880051c1d05fe02682cf215e25345d0857d21fa4bba003c2d51cbe0b5472082a705aa398c1a083e9066e0d9c1c08c7b09fa3944002c3750cce07dc37485a30bda31942bc90911086211c2da85b70fea213434084550d4217442e585cf02fe000c002800707a6365c1b0832327a64eea213c6e90b4617bc41d88430753419c3dc83a8882f388472a8e1507d70c8430b43a98cce318a1b3c367066e18242044367866e0b541a086090e02398c37483eb17410cde1b38337072302ac02682d5215e036c06f857d20a61f8a1a6c04d1ebd0cde1678367069a02ac64e83370702013416a8e6306821ba47098321215e037c5b9857d0a5a42e21c0c2d5059e387a1b3c2d51c820b542018e6308ce39721a6c607130a4bba1a0c2d51c650cce6938d9908da35ba14bcd97052e19ac81e433191ae51ca188c31114a10cb6522869102290c9680483ed1fa101a6034802e860b0b2c089866720b10bee0d0896712890a1e13a8a6884d7142c213425780560f1a127c2750f85032e01580ca83ab0de4519405b8046016a0d7c19d04ea24120a0c141164905fe2cd842c82a721dc4dd41518b4a184a09dc1e9102d04e62d58a5c822f167435240f984ea235205ec1c90c8d02d60138a9d137d01be13f805b8bfa016c03781ed017a0d1405a94210ac902f6015806f00b602d48d690db24e6470c92c8565029e1c4c38a85230d8e28ec1d493b9030a3e5205ac06f00b65252037c05b016a04e435e811724e600ac943806f26963df467d810f258643d407c80bd05d618041434139800202d208bc05b016a045c000802b0d7a151208bc5af016a00ac2fe8345250e01bc08b81e901a6490400082dd0272288c02f808c822f02d42d780f980564a1c000934b1efa043c16e80bd258502d62fe834500de0fa402d80fb016a0a9c07c85af0c4e0f1c1db844d030a111ca3a852081f3016c939806f14ce0c6c07c4103866643e207cc05b090d02d602d8315090d01be037800100b601bc35e8ca50b5e03e405a832d05ae0f9a07cc02b26964b0a05ac05b00de1af465285af250e00ac0fe810f26963df43c482dd0a8901be02d8ca5076e16bc1e3844728a5016e02d831b043e09ac03780b5022e016c07c83670205045e02d80f9092a21cc37741038e86227c62e860f22b61c6444882fb17ca2b3205ac06f235a02d402d84d0816b01bc31391ad00b603e410f826704d617f40fe831b020602d410d84ca816b46b41b3849511e6045c05a86cc822f189c452887303f5040e8d6811680b701bc2fe81fd0276016c313899e80b704ec037873f01f2087c133826b01de0d9c02d84950c1224cc62e889f28ba25240a88103144a52843a0838717ae0bcc4ce84fd0fce2b5c39c855925662094407891282071cfc30c945d020600ac0878f7d262e2b344a093a1065a0b5c0dd4103a8ba12540a984c5078a040c1d2801f1551040e2e086e30205054e2a6939c82a301bc09d85fd12921cfca2e812d113e03e410f826706ce016c24a8609148e3ff4961801d004a1cac9d381d503da043c51289ef06820f14588413b81f201bc10f826b06ce016c17489750da6)) (q (ReplayFast.packedGroup 6 0x41c13a88dd22fd02fe0028073014611a407680810022028407e839120863cac80b83b9017d03f6076802d01ca013400890af021a15ec13a93f30b223d7c24083a512de05a2076c0a3000a03b40c48dee81db0014042801100e6020405180fb000203b48688def01f60fec061876d0fe628d443340ed80663fbc6ee81890bbe3c7c11488b10f3a2b3a016c0ed0002039424a80a30022021416a802c81db03b4106857b00022014042802300220b3c13a83c511f605943808215129a363c87e80070b1103b600080e5092a028c008808505aa42bc016c0ed100a0f14458802d08321f2476e40ed900a008c1e288b1005a30c45868c2f181e50d43e940bfa6861e9405f40e59faa0014231902681473e740ea8f80813f00046c24081810a000404082d50665020600080811abe00142368d52810301cc0088001010a0014153809f01021ba423680a31a1a0624327846b1a7a35ac04d8351012a358a051c005010201cc23680110002028c0c1818d1ad6028469e8305069a358a051c0810dd2027c0398001000a0a9c23681b10146039469e80eb8642025a072c04d00220b3c85789a1000e02842be894d0672068482683450e360f2a051c001000a11ac6b540a1809a13e204fc00105aa34a204dc4e1193101ce1678f3d059e07547a24039887e0094a4e401180720014236801080730044002846b1f023f3c01c80730002021416a83c7078a026c05081468137004437480390806026c1f48005059e0a9c04f80a31e7a1ba42ce83eb1e25028e78884271e75027e857857d25de0c7c79e8fbf0bda0de40fb86670af20aea04dc03900e6000416a8fe7078e0f1405083dc807300e47c080050312374204bca93057500e67c08dd1010a3f4c01c8fd0812b17b404d90df109652fa01cc08521a20fa4002800100720044374843108b206c403982cf081a0f1c1e2841301fa359c69e889709c211e4210841f11d6486c21e843f0ac225d421c40119faa3e741538005010a0b3c7a281f702260204868809f07d201cc1d38eaf0fe61db43be8375006600041e383c51bde0624008813508ae025404b815502ae0e1c24a8cfd018633e481080750f1611e440a847315a5027e04f800508d23f5204fc08521a2020403983a707d2027c3f588671fa9027e04f807300020f141e3808521a202041678f4520ce416c0518f8b1fde3fac2018fc906f217b405f8f1f01ca3f7c23c848b07a503961678f4503ee19ac41785bb06123bd2051c07300020f14818830906ea027c0398001078a0f1c04290d1059e3d140fb902d080602848068f0106da17b41c940a188f242bc13a857f087a43ec29584e5024224b447a409f80e600041e283c719fa02148688081000a0b3c7a283a7054e411c7f88469208a100c04f80571e1203dc24f8457207d027e1f4811308d24114201901b1d5e1fcc3be87eb0f720dd401981f70e960284051809f1e5e03940c1894701f61d8411c82291e1103968228d03070e12540198113026a115c0aa8157207e1e2c23c881508e6009c60f8531176a2ebc66e80e4810300046c3407380e603ac7ea407381d63e04002829701da167407583e9059e0a9c37480811e7a07dc333846b1f9e100c7df83790bda0fac2bc80731e25020614b800504b203b40758081010a0b3c6e880fd881a00cc2ce82a70dd233341f4843119923cf478981130cce0a6c3e087bd0f721dec3b587d7108a216c09a80c3018a0d5c1ac86150d0205540ab80fd012e0c8c39d86550d36435a14dc2bb063e3ff212cc0eb04b10a5e0758177810a3f4a076cfd101d7001423680850e3a02040008a3507d203ac6c3802701a62722075c0051d5e1fcc3b680011bde361c06180fb139102fe19080a314b502061f48001010a001416782a70306434404080bf01d603b47a28a351f5a411c0898eaf031a1fac3f7904320ce1ee442284032032204479690af0afa15fc97782b7063e52c40bb8443052d03b6002846d010103ae0028001010203ac04080ed03ab11b400240ed81020fa496687ef108a1fac8338005010a02fc86881831f3a40cc0c6902d080640344088f27128e08a44b980fb1e02097496b40bf97fa0624041c46d1bdd02067ea82cf1e7a001405f8f81031a021416782d501da02047f48fed01063bcc20188271f7616e4114829a810302fc7c080ed000a063404290d107d21ba40408fe71bb23bc42018fc507d608a478d4081817e3e04374800503ee199c07682590066333404290d107d20a9c17481d50ae215d42db85b50af2241c15d83610646437c42488470ec62134340812f0d42173c2e8883701021f1c02a82e683ab02fc7c086e9000a199c0768337000a3e040c6808521a20fa40ea828388063f3a0eac3ed05060de40ea88271dd50fb62f6883d04523baa141c1f7212109660008d6481db02147e98005031a021486883e9059e1ba41418fe71bb2100c7e283790bda0fac78d80a9215e087c2bd857d0afe1c0c12c831f29621b2c23285bd1fc63ee422c80ed1fb50a0e374866703ee06341f485bb066e3f3c2018fbf06f217b484840bf85060012039c2bb063e001a008c77d0eda04d40088073017d0f4e77a931912e50ece4c58b1680830c2410f817d121a4fe201cc0390066010468643819f763c3c3998dcc866f3744141c1891f0107660ec8c5884431a4c3ab828308d2) (ReplayFast.packedGroup 6 0x55e011889d0e8a055a020c74500460a6444e804102af252409088c50b3d010601182991896227432e8745228a2314104865d0e8a055c011821f054a0104360868f0e9d01061688199055208b402086910d6a33fa020c30500820dfe6b0945286f351d456642998cba1d140ab91450046008420384050c4a18740d286230df206643fc81b1011e0de410f830521d20dfc06a80cd005e0a6409386a886ff0b440ab88f5110e1bf455143798e8a197418a81a485b724745cd41af80be01740d742b586fe33f41bc8cfd071633f416d8cf70726339c1d58ced0b46152463d811d19821ba463f8ce10eaa10fc6668cad08f20fec15a8427064a32821d5c46119990e4e22a8ccc87231394089438182be0bfc888847b09c6051a16dcccd19fa119c677839118f60e041bf8cfd0b5211541e7839319ce0f2c16d83ab24f611e4a4c8428879733f42d4838106fe115467383cf07de150c16d862f113e44444878b9a85b7197c32e82db075733cc1d58cd886ff0dfc637439399fa33342308cec87030e04670439199fa0e2e2368ccc870333f466685fb0716119c67784010dee11541c08ce7113e13840af864307bd0e2e2338cef08021b9c1c0c46d08aa31ec6338ce686ff333467e846708aa11b46778ce718a631ea1bccccd08ce33ba155c03d0b4a322a149c2df05560a4a1a6c34d017d0dde85b8eec86eb1d1c9e3436d913e0c0a0f3c1e71c65078e0f192be86c307a401580d3022104060ef814b0202129c3bf878110161f849e2847686b3169c8be820682b7056c5a78a8b17c62f4c5ed8a1f0e6e04bc212435199f60004198d217066208bc11e8efc8663287473c41d583aa08bc11e8f0683ab3b0c11b8e7c838f071c0ea427584ea0cc210ac27504290d3613a853c868b09d4642426184ea098219cc27508350cce13a83f882bb09d40ae41ab84ea06aa058c27501610cbe13a8966864709d43d1430584ea0cba17fc27513250bee13a88a085df09d44ef42e784ea261a16dc2751431054e13a815285b309d437142d584ea2512167c2750e1d0ade13a85b0853b09d44dd429b84ea0bfa121c275048504ee13a813a852f09d44ca425984ea2582128c2751271088613a897480cb09d4032420d84ea257a102c27511c1080e13a892c83f309d429441f784ea21b20eac27511f1074e13a888a838b09d42df41b184ea223a0bfc2750bed05de13a88f282e709d4477416984ea23b20b2c27511cd057e13a88e482af09d446f415584ea235a0a6c27511a1051e13a8726826b09d40e9412184ea26ca089c275091903f613a8197050a067443640ed804e03ae0a6869681cb075c9b940e388c2118c73140df8faa1f648338797040a080c2b780030499036e163803f18f102fe16d800505b1028e1c59290814300ac0cc4097800a4632042c3b9205d02065a288b680eb0a740de40739246289c527402d8b4a0bbc843402580c24a6c015911480231d148b6400793aa01e403d89b8800b01cc01680a3000a0a9c03a8085000e1ba42d18667064217bc15d83a90f7a210c42d87a90c221a0452d85cb001e1b2a003c007000a00b4040808508da11ac78c8097025e060c0d88025009a00444a680dd13c642bc11c857b1d96363c4964097800e00140168459012e0a9c03980a300ea11b40d8846b004a013400880a11e2a3c6405f894d01ba037c05290af0afe24b40868966817f001c002802d08b211b478a81b1004a013400880bf039e085205fc025012e0014016846d0362013417d857f0425028637480ea800f00140168459012e020403a808508da06c40128011059e0b5405089a1000e42bc01181e902e648a43e584a10af61b2490880ef0472251417d8d8f1ddd025e1538005005a01cc05180750dd211b40d8846508d6009400882cf05aa3f841bf80970306066c05f89a1000e13c482684a1262603bc38d815e817f03ac78b409781420d340bf4085812e0014016846b010a11947f1409783aa00b2042c02d004a0134008800503623f9c22c8fdb215e08542bf81c1039e259a03ac02d000a11b40bb4025810a0094002802d08da3f4a012c073005a028c008800505aa0a9c012807508da11946ea40758dd20624327809508da1194110837f1f86026c78b4025814600b437480730022001416a82a7004a01d40c4864f012a11b489386031e36026c7e2407588da3762012c0a3005a1ba404290d100e602040088005054e01d4012846d1b720c8419b8096804b1ba4019811303121164327846d08d63c5478c80251e2202561fa8094804b199c0fb84e100720e0405f8471087e10f4012858d07c902fe2dc837704a249fc04987f70bce0f9201cc479007101d604290d100ea0a9c002802d01461ba40398189012e0c7c2368667010200cc08981f700220b3c0718229251e097405f80570b7608e497b88e90f3e07144188093115502fe37880951dd501d6016808521a201cc333800503ee004416a846b08da24946eb809b1b9e0de42f680750f1e1b2c3ac831f010208a494793191b6501d62dc85bb1b9a19846d9402d810a40cc01680810022021403a88b10d5d01d601680e501460204002807300220b3c02689a1215e15fc13a80db01ba02949fa80751e3e11a4795845705f63ca203ac321138a280403a8ac8805b3f54076804d005a00140fc8469017e03240f4902d0336)))) (q (q (q (ReplayFast.packedGroup 6 0xb741ed42cf800212542c4941f15b6279c1f98f68855b2da41ee823d10fd0a7e6fe823d1cbd03de1ea80f6853701748354269a54a336c2cf42618aa209fa12fc9f513ee17544f5425792e20d3c8f0825e84a713141e54225851e51c210dc4bf079507d644e88c512a247b20d7c1ad03e9057e02282b5035e057a10ac06f14a504ce099804300763742099c7211d3d00c60998c731a5a00c46d641f38e8e24fa0dbc73f111a051a0cfc40b081a01bc29d4173827e07a40b940afa5e20a6c05789770269061e1d084c3074905e626992a282db2e0401189c682bf008457a80a9032e0674498802f04a609a40a6415b8b722822081c0610119002e3dc905b05be08dc974800b0b8502ee02780ba819f0b0c353936c8177001493c408d8206023202ac199004618bc199802b00b6008c1d386090cfe10a412b83c5092a49ec1b0811103da418c20a8cbf004603ec174813f0936272c22782a705a2427c23a83bb066a01541c6816d277a009a037c2f302be09fc05d86f700de187c0108627127e14d4297802b04ae132c177813f044902ee37b806f0c3e0084313893f0a5e1492037c2610176033c03788c70c7a370a037c0cf00de3d94a4980d4819f01bc0af837d04fd02ee03786bd1eca057c1ef9157148901be37b806f22ae269c03780210176056c4168179019e032410a417982be02ec037815b105a085c01591570dee061c0cf415b882e02ea037c06f02f237246e0841b02f201bc6e0815b02be1bdc0db827f043612fc0f941b79b92507c1c081b683e714e4270806f02f236fc02d844909aa3b720bcc15b02be227c37b80dd18d200ac0bc90fb28ba12fc4ff417998d20b920adc06f0dee269c0af889f04c2243c0ad864918d2110c172415b921e09842fd90b925e2326443c406f82be227c13086f7017201bca2e81f304fe016c0bc84d1121e15845c3835b0bf638a497883e5297243cc900834d0c02056a0bcc15f0dee01bca2e81f304fe227c0bc802b097e08964ff8b68842f00ac4cc417980b61bd425f84a30a72008437b813f0b1e480439184330702328c181804f02f107ce37b806f0172057c8ab80bb03d2269c015818721aa067e1e2865108fe05da0c3c9a7005607ca05dc15f04fd01be05d8225092a057c037941f030e14b40af91d506da227c21e92b716d1061e8ab815f0dee1bd427e819f113e0d9410b8933053e0ab205dc225283e1bdc167838113220894167812b092a098427e8417118e131401382db030e155c412878109b202ea167ce270e0e3d442368f46844b02e40af827f0437057c62e84cd099600ac2b089d90789057e01086f50c4233ac30d81b10436057c8ab850082bf0f3c20c861b0c42008437a81b1043633ac0af8411044a0b7416b8a61023648fc1e2422580421bd40d8865d19d61bdc67d8487256e0b3c11283c4882304fc713802703123d4422c8f4a82bf0f3c20c80210dea06c432e8ceb0c4a008c37b815f090a1cf41e285c506a202d21e7c61b0c42008437a81b10436197401186f7083e108431e8411084637141c083ce8847372422a8dc088231044210c41f0c36188401086f50362086c675882c883f0f2c20cc61b0c42008437a81b1043633ac326861b0c42008437a81b10436197467586250046098437b8419084218f4463841e8843455c263441f9b92370420dc4551b8910660af82d918e2453c2634261874e10648ab86f70dea4e84a21841b038a4a9c95293170ac211fc130842312da2da220cc419083748c47b24419a93e0e9c09693a1226a510a20bc2f30046227ca0f81770d221cfc37a8c5d00b6087c07782710242363c00f82fb10c510469da813f1c4d001e4ea800709de27b20e9c10b03a5049609293b087f310bc1ed43ef924e0fb6288851d16590f2e12b83c7000233ec46783ca87d71d3c18d43df84ae09fa1e9c28b017d0f3e22080be87970b742c082eb1c4e3d947b48e8b13623db21d5c5a708dd04a63db8128842b18cc10a439f895a18c2099c03d006e010c6834131826204cc4ee4393815a009a0b6ca03142a05b450043638ad213220eec14b270901de0a581dd00ee0d8a1c5c72329410df6015848685db1fe40bb4163894e052c0ef82f50d16098c3f08781101e4d840b14133825e04cc50f4131825e04c4545405d80ba017c17d40c181f60bb4060437b8f1a32f215bc3f71d650ad6054922485331cfc898422588fe0ada05dca07017626da09dc10702750826495837c83df0ad48eb4157856a41b2094c2b510f903e615a883481ab125435e8a44819b252409040418e8a008c010865d228a055c20384050c3a069431181990ff206c410480410df226b4338940b0046023c10f817d0e064fe46b0822480830824011802102ae187431187f9036219743a281a5033228b420280410b92087c38180cd23060e7c4cb848103de03e405f8314819b17248a280d5019a0c5407e837b02521a540334209804619743a28157034a066404784050082209c6b08023033218740108623011e1fe40d88407228a082437c8671044b272c5664209843e089418a8021017e0464066828482af451432e87450046037444e8c4b02ae0ba40cc88c5041204844a888ad092a0a642bd82a90b8e08348ab91311ac22cdc44d89ca8533008c44e822d0413008c62580410cba082410f80bf00964c844854209862a) (ReplayFast.packedGroup 6 0x101c08e406d8202008c31791c30056025c174805b0c120f141e3849501ee148c200821f19c61c0c07680e528ea01b40c3819081cb039423a40f78056008c31783c5028201541e384952386025c02d860901ee1dda080c02b078a0404011862f0056025c27e80552386016c0a083bb01ef338c0769475063601b407b818703cd0506011862f00b6086c8ad920d22721c542c44101804613f402a84290762086c21e80d881cb4cac05940818232036203bc27f01ca2ec4508816503062e040a08b4d00ee020424e8e7b17222b64185810110de0e1c1c48bc707162e9a0a0c1d50bc501de03b8b9d02ca147c0a08bbe810328440728081176105965c0890102d605945e3416b804e01dc5ce9157177e14440b941659422077c01380e517621cc41b887e1101e05ac5df8165117e149c5dc81b516bd05ae03b8b9d0a2e05ca0b2c17b178a009c0f585d280ef05ec5e28b8100ee2efc5088165073205ca0b2c16500ee2efc0d18bb9053205aa0d1c07709fe2efa0b5c513178d059603b8bbf004e14540a0cb81028205ca03bc077172205ac5e3817b178a220c9bc802714422e042918165177105ee5c080e517621c94508416b80ee2e4450880e5176240d4040cbc50e4a2e0203bc0e5176228440a584a70346009c0bd91ad139e2e0403b8ba7241a2ee40b5812f0a161c141cc8080834728440728bb111062f142528b8082f72f1c50880e51762009c5c08a21094a2f140b28bb9241a1f140bd41658e6228440eb82f10fca1f6c3f0880f01ca05945d8417b939e01dc5d340e5942203945df84af17020e64a1640e59702077c0729157178e05ec5e2830f096a19ec62f868916bd05ee07281eb09824652072c02701ca2e040bd8bbf095e0e6447b417b998e09fa072cbc5004e04bc25a8b5f05fa03943c087e103b22e02072c2fd01c905ce95984af142105064808b8081eb16bc0ed406989fa294c07a4065804613f4a18889f18ba0084086858914a603d40348065024a036207ac5c119c63b742888e2481930f4c06c4069843e0674025819704fe03bc02d80c9040605340348588814b05cc07a915709fa14442838b270da205d41b7826103d2087c0778135133a27cc5828adb11121c94590847d014903d60b983ed028213f407a414187d20fbc0b984fd02f6068c28e802307664c2425f814082f713f40b981e902f6174c56d41a382e607a427e85d282f714740118b2f13f22c2c25a81e082e70fa41a3851f02e62994283890f14c505ce1f48b3082d3278c56b84af05e61bba0b2c26b0e120702074c2b30e3e03a20aec3cb044a379a08ec02b01e707b408840a590e60c6c7b2406b863603cc052806b023a161c87f81a30679047634781a3032e0674025811c80d7029418d80f30346065c0ce804b00d61a4408ec27f004205740b4406b832e012c18d80a503460eb40ce8021023a49a410f80ef029a04d4032806b12160be448b833c823b09fc079c0a501e603f6020831a81e732bc18d40a58346029407980fd2406132c35b839481fb0c6c13f810704fe0084064810b03461adc052819d009605cc07e856925cd03ce05281a3032e0674079811d0d6e05940cc836282cb068c0cb926900b618bc62e82032862363c2c4411d81e61334265819922ae49a431740f3804601040cc84cc814b068c05280f302ba087c08e84d10d6e09fc020916c823b008402580f30c6602ac0d1847d09ea0574052819903a205ea079c197033a012c09a8165023a03ca0b2c04b032e080c0ce8165026a029401081bb0ea6124c268819903ba1f7c60c827882f705ec49d41dd83760c6424941bb833a059401080fd0629029626083170346029406480f5a40609fa052c021032e06740258633050a04d4101820501ea4922048c6ab15b501361078005009a1d140208858809b087c857857f0af6008c09b820f017e451404880050f6201342cf822924724b74152404d800a01340dd804d026e023407a82d510e62624713406580ca08b2048c04d0046035c0529183012242bc0be857b045907561a58026839f1a9c75c400b855e002a0e3c3f50755070624e81dc80ef129c03b41bb8382071a016c3fb005906e601e823482bb07040ae40b1839202c2043c1cf010d06de0478aa283231acc0c841ab80e2195a0d3c4a912b9069635e83e6832b07540ca415d839e0572089c1ab263502c60df80b0810f0704197405d834e00941a88113036e069c0dd802519f6197410f804700561ed4485808700ba197c010800103721afc0d28ceb05fe0fbc49d41b9805621cc0dc41bb8056011c043805d2406442a0dcc047010e01743da800123e2132c0fd82d708f60c120d3c113005633ec0db80710002197432f83bf043e240c0dc87b505ba069c35f829d03762da20d3c2dd15b60bac3008ae313822b7c39b81a683730d440db865f00020184066825a836f044c015827e822706e413f810b021e04249a581b7059e01840128bf705b6294c317842901b2135ca50821d04ee044a16dc2cf00020b6a167c1b704fe0424087805b0002162438a941f0ad201bc14d862f0852148c9388a40836f000467d82cf036e0cc216dc06f05bd06de16d806117ee087c12e8019000213444a481b705bf470c88242db98ba4412167c27f00b60b3c0128109043e000467d8601004a097400c8cfb081e44142bd91c3133e)) (q (ReplayFast.packedGroup 6 0x5f404492f50062009a044c07b00a20fac487854b193208cc76e408180ca017404b807b00a21d2400f80810dea021c03681c507d6087a043c0dd118e1784566408180ca01ec00f80dd010206144638dca810301ec00f80dd012e0174a2380ed028a4bd42f080270312292c51e853e80f701443a480650c4a479404b80810802148c0438001016e02241db806d288e060497a865d00f60b9c694858f132e0c6a044c18506f1021e114862500a2479404084010a461d240328087104e01b427e82e90c1212ac37c87350d8610ea043c065104e01b4502802716ea2e5460382568103020432e8051043e01948de81c3003e05f40c587490c46187418d89b5010e1b7416c81b681030144a38865d014208a4000809723ca1894032801f010224d408c8499081603b4a2380890ce213b4888408981a2272444a408180a251c43a4865d014218740408309288a02cc06c408181fa102a03ac01f04fd014600f827f00a201d404b801f00ca023c04480e480a3020403280510c4a032400f89c900021254174872f0dd6361a040c0750002025c8f7405180ca02041748051092a01b40de40a184420c6a028c075012e020400091ed00a2135c4e54081843e025c03a80a101ca032c32f91ed078e014432e801f246a03a40a38735063604840fa8349003a020409e40e9812e01d405080e5019647b41e38719022a124418d92ed05510396a2f90228197028403a80971491028600f80a0819301d40288097003e3acc814823f1b020286050808e80eb0ba437780650111014600f865d00a20194047865f139201d40448d7e80eb023c27e82e9070236544e48a351aca11546be4051803e0194047809700a247b404784fd05d234ec1db84950ddd014600f8065011e0c6c02080c90cbe025c010822900ea1a440d8817f00a2032c1068401104e27ec287882112c6501c9fa853a81971a440d880c90af6188c6c781610a6e124c273882680eb019418d865f00ea132435c4075803e023c17486b500e90326010865d01960c6a018c0310bc2063ca3a40b382a613b4972407d80d604fa018c2291485007e000805b0046087c07780e50b1203a4018807d1b1e007c0f68135284218bc44f81770dea0c544a8831b044202cc2c7869112b501f6018802300b603942c483150b8a09648e1401f806213f4011805b00aa03942c482e9003e05dc31786c728ca01b46ca401f8046016c07285891b1e00c4074821f01de000438c89510636004c00e801f062a1a349e78cbf06760a9417d80be80630c6c18a82a701d2008c02d805501ca162410c8097000203ec174830900622674110862f23860d2465d807d01da061419d86d7197d01f65eb807d075e17fc20e83bd115213ac1b4851b152900c601180e500b6162418a830901d2025c00080230d32008407a85870b66470c62e81f9054e016c0648119222200c44d188af13964af422740f5845a163c05f891901b103a610f80ef000211340f48055043e03bc011805b01ca162462e8d8f026a05c40ba8a310c5e47548ab889f00020ba4088882700d601b4074834d0411039610f80ef0002008c072844d01e9039604b821f04de00048f6863500460ba430480e517ae01dc6c68aca81cb1c5410f80ef0002008c07280f58c5e1c8c18a40e583da50848ad40d189d62b3203ac32d00ea35fa065c6210c360bb2059c1c9037e053409180be810f13043fd408187d21eea039c3fd035242ea036cd6100020bcc9d04069a46a087a032c19900ab01a4011806d2386019402a802b0c12121c24a80870e321c4438d80f5078a01cc27e8401080e1b1c04089ff019614ac36e80ed132218dc1398bf50165032e1b0819e80e7021c38c87110e3600ac02a848700da01948ad89ff294e0344065807281a300ac032802300d2021c02a848700da1c448ad89ff0e3203d436e836101da18dc1dd855a810f00ac02a848700da008c03485830852470c03283c5010e039407b840501a213cc1cb898081ef00ac1e28cbf010227fc27b40e5810e00ac03283c500aa121c034802300da10a48e1948500e6101404084cb071e032e99480cb03d22182043c02b00ca0f1402a848700d2008c03691c30802101c65f808113fe13ec1b0853a810300ac10d81ed13b101ce20580d3010101b60158065078a01544a4941f090e130c129802300d210a402d8361010e01b48a28072810f019402d80230802122c2c4407380ca01541b0802b078a2524a0f84870986094c01180690852016c03680b9080a034424584f328fa2a94a2688fe80db008c65f833b0b12087c076913922f610f41d8855a80d301a401080650c3e189c02a899e80d301a4036806480d30154015848700aa01bc52984cb092a2f5c3049431086601a4011807304e6348c082406980aa01bc529802b13fe015403781fa80cb0154015848700aa008c317806f00ca1cfc28686ba80cb008c317805500de294c26582170bea008c317805501ca12540378a53113e00ac02d80f7103e18dc03289cb00d20494043811281ef008c30485af228a4b440d68bd701ee04141398d230aa503de0d6839281cb4634011862f00aa01bc529889f0056016c1fc83e30c02475409f405580aa016c18a87230056008c1b3406d8056509202ac0230c5e0d84072806d00460154214802b078e0f14a4280d881cb01b4011862f0a76) (ReplayFast.packedGroup 6 0x37447ea801f1ea6005c74f82bd0daa00341f4862f004601045e48b4f0dd60b740d98fce801b005c74f80031fa6007c7a982bd1fa208f459a87910fea419c36a800f1ba23f5400d8405080e3efc7e791b72546114479e84d30019006e3178041173d003e00b8e9f1faa16ac0018fd3003e3d4c15e8cc9007602642b587910f321e5c3c990670ed621343e78751001e2f4487782470ae215dc2f885f31fa21b5411e86810bba1cb437581ef0cb2215c42787fd0f0e0ffc0628765069e21d41718312801f0c7c00780171d3e3f542b587990ed6026401d80031fa618bc1f480eb0189003e00b8e9f1faa15ac3c987510f2e21343c89067007616ac0018fd3003e3d4c15e86530cbe3f4436a823d016e17742b685710b6615cc1d38bd104d21a04a2e834317050036a038fca8007005c74f85ef012a006c0068d651f02003c08580811ea60af47e8823d166a037c3c89067049a43bc00180931f7e10d47e786ed06b20d5c1f48183282d02060068d65001e006c03580ae801f3e0404a80171d3e37440998a8920ce1e448448fd4801b3e0400b8e9f012a00d42d380cb1ea608ec103879120ce43bc04085ef049218ec126809d0126003c00487970fb21ee482d874d003603246e8804b19920af40b7800d1e7a046c06880d30ae6088c77691cd04ca25fc3c380a31f61034e7a980171d3e00d42d3823b040e1e4482d804b03e220bc7e885c30b723bb44bf8fb081a3046c7a980171d3e0af401a85a70476081c3cb87d91faa034437482a106aa198c17b89f0801b0af4126809d001a00241248c6305220a4c170866902520992068cf53002e3a7c15e80350b4e08ec10387970fb23f5437483570306034a065c0171d3e00d400d85ef0b4e3e0406582a705a2082c79e8fd507521e42065cfd5003603246e88f8100d6012c00b8e9f006a17bc41582c90f220ea40a18f3c8193005c74f80951512419c3c890951fa1020600b8e9f010208fc7e84081802e3a7c01a801b012a17bc2d3820707e224443c883e920ce2a241268dd101260204052c02300ed02064008f810dda3f3a00dce411fa2006c6b280171d3e08fc84a80950bde1e4483390ef1f7e1e5442287b91f023f5415d845921be3cf47e580a50cea049c5438fce8037000400b8e9f1c8200fc04a85ef0b4e3d4c160820b0f22419c544824d21de3744004800d1f7e3f447c0810b1c8202040c1818d0506006a040c0171d3e08f4720803f0582082c3cb87d90f22416c3bc835301020bd42e18eec812b0c7c06480cb012a03447e5907d002e0b72068cfd508b2390204ac0951ba2012c0658f53002e3a7c068823b045e35940818eec81a7012c7ea8017079231447e784511f95034600b8e9f1faa032c7a982c311921e5442280951ba217bc0688f8121be02941e48fce81a3005c74f8fd501963d4c1618ac48197032404a8dd125aa39047ea80c9063e116494c8fca8103427404040c99e7a0c847c040959faa0c7c00b8e9f012a39040658f3d0236032416882a30b0e15fc3398f810c120b243748b511296038451740c981963cf400b8e9f007602e42f785a70c1233247a982c3041643743c887970f2a1fd44268845051a3f3c7c083270dd251ac31d80d1288203247e540d18d3a1a8c35381568197005c74f82b11f0103263aa94071f7e42ec0bc4095802e3a7c2f78099059a437412e8f81193e1e5442285a70f0a09f4a354017802e3d4c04a8dd11fa2032472081370216359412086d51f02032c95b8adb1fa6256436480d325e9032604a8dd1019603646b2810b04fd025604a8fd301924adc72040c9812a3f4c67d8d650172032c0958337035609fa04acf81002e3d4c06480951c824b440e58fd10daa166479e8fd50cce1ba4340885b20ce002c5488eed04523c4a04ac0171ea63e0406480d1017204ac0d78fd5017e025422c8fbf0eaa3f2a06cc0171ea605644f182411fa1034600b8f5321062b147e882411ac9005e00f800520c63f4c107905d042239047ea8dd1002a005c2be857f1f0206bc04a84590e0e3efc7e59303261d032e0658fd5000235948318e411fa203447768239000a2b141658f8081a3032c00282110af64174009822c81973d4c065865f21f233ec7e886d5002635942cf8241019a2b6a065cf811fa63f543748c1909b630ac36a8bc881930afc7ea40b79f623f44036815a816b015413f40b39832136c0e78ada815f011c2c7808c80a346640288fd508ca390200ec01d002a0232050c5a71c85025e8d38e8a810f0ca486540819aca0564720407b84760ae203ac0f103da0ce41a2804717e5019600f8486804f5064013405181c64662018cfd11dda4b2c6b2401f80ea0204018807b00a21d2432e821f014209b42fc801f03d6455c8b782a90dce282c36f401f80f6007c06e808100a200c432e806500ba028410f826d0452009c4e480871a2a24d424c8089118e302c6854089861201b2043c6c300ba019402882e90c1213f42b086f5055210ec6c787a109ce0c8a040c07b00a21d24032801f0002158c87b828f0c7a272468983b7118d00c604b803100f601443a48065003e00042b190f7051e18f4a2d80b502b900c618d803100f601448ab920300ca1d248b782a9012e07ac02e86b5119a05fc05780b7073a0dfa018c05d010201448de81c300ca01ec00f80dd012e021c0369447043e))) (q (q (ReplayFast.packedGroup 6 0xba40038307001a0f1c24a8a9b0ddd00560038010801b001c008800d15b60c1c5668acb15ae12dc439942c801b008c006808f085d0036003800d00220c1c00a841309fa0ba46ca8089000247b200acb8716ee2e7c1958b9a801b1914003800d00224e8c003801710e6005200bc00b00060f441fd8a4d006208f40008f6a802b2b2c56b889915b900360038306801737bc0108daf00ca00240038ded0ca6374401081331b5e372c84486e901421e542f685ef08ce0d7c4228de11b7637a430a83e901350026004827900ee002c006802b140a37ac2ec89e2801700246e8938b1bd634440108daf0b5a003434382311bbe4ac46da40098012019c6f340098042002434c800b009e002400a8dc30d32002c68880211b5e4e2c00b82bd1b95005e0108daf1ba216b400688b9061236d2005c0011b8600846d7800b1bd5005600486991bbe00846d78deb00da005c2dc80211b5e04cc5044009804236bc6f580090002370c11e896515b5002612e8015001237ac0108daf001a349412f400980ee02d40108daf077e34946888deb074e37442d6800d1bda42541188373234e1e446da80090c16419ca4d824b1b75005603483a7078a00046f58021026636bc6e1823d002901a62748dea804300344f180691b8637ac0498237225a36d2006c021001a01a68318068801b259400640699b42020c6e84021801a2594000938b1bde0004688801f1bda36bc6e88dcb21c20b243d7879107d20ff485d835f0eaa026c6de80991b75003600680011bd637446f7800d00ce379c6e1800b1b5e44b46da8021052a36f42368da102360b4c8f84021874e4aac036400b9ba237bc02182c3079a08f462d87911bbe0efc1af84d708f236d400584411b7900360338de71a2200340348dc302b236846e880211bd2119c6f740219bd637449c58d111b5e370c11d8dcb057a4b643c987510ada194c62d8ddf00f60d7c1f48021097249ec01c82d70b1a15fc8608629169d01a6006804f9b5e37446888037271634946f58def003e37b46d78dcb05921ba4504857313e100366f7800d009e368405d835e809f11b46e8400d9a22370c0ac8da12716024c0348adb009e43e41af927918a200341698959209a0f846e540699bde370c6f5938b00d20d046da4069809e0a548b18dbc80cf37bc2308dd080cb0b246e540179a4a08f40008dc2800f001c0328068800f001c03283c10046036c003c05d000d00566e18ddf1bd636bc0678dee800f001c032806c800f01941e2801f0046019c21785af009a084c00a80171946033406f8bbd000e351a06fc1ff04821352066c54f28aa3da2049c0931bd5005e00f80650b3e0f1421785af0426004c312865f019a037c8bc8185002d037e00f8487092a4cdc0de406780ca0f14566406580ca017400f806680cb037c67d806481bf037c00f80e105ba008c46740e1803e069206fc02301b7007c36d40d988da115472c40a18dd20282069ca3508da292a068ccf1099213341eb81f28197000c75b8e951d72165473f88b2812f000c8e48096819300f48ae40c5977a250a042c0851b0902de1e18bc281530e4422140a38baa176456d402fa61a028c0f4821f022203bc01740a3a61a09fc033821f04fe0c6c00f801080cf0c242cf402f84ba00640ce8197009605340fb8135005e064c1278481015605f45068066813b042c0af40998bde0ea204aceb9206208fc6c34017802e3d22049cdc30482344200dc01b1e150206008831c80830a7c7134031a30240ba00dcf23048234fa00bcd5704823e62007d45728a234dc11b8d828007005c74f8fd1000608fc11e8d6500023d4a001c01b1fa6005c74f80311ba23a343cc876b0f22416c0408077082a3f440018f131f02003c7208337038e3efc64489091ffa0974776831f25ee036c004860d297d003e0208f810126006c7e980171d3e00c46e88e8d0f2e213409984151faa1b54374800f016e510409c86bd1f9612e479e40419f02024c00d8fd3002e3a7c0188dd11d1a1e5c426879120b6020403b81331fa2000c789809505a23cf47ea86e90cce04e408b85cb1f9a369c7df8c89064a4c340204095958a024e00b8e9f1f020b247ea404180060104789403180623e0415380171d3e0af41638f5300fa3902018c0031e263f4400b8e9f0126359476c879120b600c430380171d3e006c7e98f810126359401a8fbf012a1eb47e740959f02006c7e98fbf0bda02541f48099002e3a7c0018f1301263f446b28ed90f22416c01886051faa252c37d809d050e390422c89ff1f9502767e683c71489026600d8fd301021b2204ac0171d3e006c7e980931fa2359476c8795108a437c7ea403180063c4c969881d0061024e0018f130152006c0fe810b008a0ad498e815f030639047c080930812066c0d081550f6a00ba049c0171d3e006c7e9841500063c4c2018ffd1f9e0c7c37680da806309740184081843e005c74f8fd10102359411f803500363f4c0018f1304ba004413380310b3e416c3c882552669020600d821f002200044398f528083097413380308037007c08f400f9faa3f4c7c086e9002e3a7c16485ab169e27c4a2082d70aee3f2c1ac9407217613841fe400da83e517417f40039f02000c7e9801f1ea6091400b8e9f057a3f5400686e11fa21b5411e88710272199479e828b1f9500360018fd3001e) (ReplayFast.packedGroup 6 0xe0c0084015821e042c015807100da005400d801d23923b140108275135208f4008402187d202f4039401d802a043c084802b1efa0034005801d25c651cc2bf86bd00be02a4648401d803601b4001871d0046042c004803d070a1fcc3b68071002200ac07d801d004a2814061812f0081007603883310021006e00a806d0216008c02d806f19f618bc1f484010006002420a8133070a1fcc3b680c0802b0034005806d021600ac35e80d500ba104c1fe80c4801b0034036800b0e8e00ac89a86ba801b0034005837503da174c015829b002a04c41808e26802b002c0f691950ba600ac14d805d283e0b7400e810b25c601242be94a10d050036005801b12b200ac00d810b001a00548e48b86801b042400581ed0ba600ac14d810b0036230c841912d25c6012413a857f283e02f4006829700e609c458e40158016006c015802311f601c400a81950021005600e810b005607b42e9874700c2048464e90bb1779002e01580710042002c00d801500224cdc013401b804600ba00ac0a501460052005c10b0042002c0a785310059002e005802b0216008c057933700363da40568852801700ac084802103da01b4031803b0746002c0238344801701b4001805108f2002a01dc0210076483403691ad0056042c01185850b8e0a041cd91c307b2451c26680752772466201dc06d004246b4015810b021207b401193170b0a470c209840d0d06148c8b5920104a212c48cc402f842a18ba016c05d0825006e0158021266e14c4057801a804f042c0158023239230bc5038c31062223ec0159337170e022c03791c8804321cc01585248037009c71340118022006c1798d4680370ba40088acd00aa3614001802306360c5473d82a7000a34bc33c83e90d921bbc12180c6802f12fc569401180562b32006c0b1017d002e06c918a800f006c006800b043e001c32293a30022194c00b82e9110205b45c28b8303ca0e7a00dc00b0006119c8184017800e087c008800b002b21cc7b4400d801a001c615400d843e005c00680b90016001c01187b1205200448b683070e522f045bf8ad7139a141418681e306e2039c3f28ba50eea1c0c07f840328963e6406e8267247202da005c0070046194c00b800b043e1914006801122da0c1c9d180b90e520054439801b16fe2b5c4e6850506e208fc52b401b910200ea00ac01b002e087c00680b9000e19149d183070022002c00a80230dda2f2456e8bc313a6000c11f845b06f5006e003821f0c8a4e8c183800b003608fc010401b8ca6002c003821f0c8a4e8c00b800d0172008c008830722da1ca40178043003638cc01f80150006008411e802c805f2f045bf8ad7061a08fc0174043a2ce00ee565816d170a08fc07f81e50eba46fa017cb7f139a295c1b5402d87ee194c0168b8302da21745c2402d8046194c1ae87e928461f943ee83b50eea054407f85eb0bd2274434f80f880432b2c56b8add0a26459a00dc007043e19149d18017001a002c00a87b10046000c021801b004200b40ce819700d6074c217402d8096008c3298af501ba035c05383e901560cec0a880ed0589008610f8007060e00442fa401b803629541db802f0231006e02283a722e201b2005c00b002a001c00b85970ca600840168dfd0076027474085ef0006006c0a890871086419c34290648077005c0168dfd006610bc00b802d1bfa00cc7458007016500ce0358118805b005c4ed4021802e4dbc03683a728fd006e00a8017000e008c2ca8435056d005600b8007002a3ada00bc04d00150056001800718320054174823d002e332c0489024802f080400a801b05d2002c00b859f00c60efc97040178016001c00b83a707721bfc6c24017802a08f402180070ca640cc4cd893c802b002c10080070ca63dac0168021002e00547fc909d0d623612016c00b0086001c3299025076a00b477f833f044e0a9c231807d1cc100b6005909d000e40941da8031078e2b3200bc0071ed63adc0058021002e0052010c3b9013d0056003833f1dfe002c02186531826089c1f482a7118a01f46c280151cc1006e0038ff91d6e01b42cb8653047a1efc420879b0cf9005e0038eb7092a42749588031060e1bba00ac00700e200c40198653044e0b1c7cd400b843e001c006800b000a0202005c0070006002c00b83fb2392266c003800d002e4724005800307f600540088adb046e25ac8968376802f0054006800700061c74005803d0022097400b83a7070a1fac8338021045200b49888f0b1e4e1a9c56d912d003500b601080071ed6266c003800d00222b6c896896a8043003400380030e3a002c01e8015002e0e9c1c287ed0ea200848198f6b0ee63bfa010c00d000e000c38e800b007a005400b83a7070a1fbc42280110ca621cc7b690851e91005e00380030c8a4e8c18380110046194c00b9337039a3dac0c1802d1e1608a42c94017800e000c38e825d0046194c1dc806d0856167c6c28229272621a49884015800e003400183070022008c329800b205e3b1400a80171ed24cdc036842b1b06167c1148f23037201e42fa4017a0c6397c2369030802b001c817865300060e9c15587ef108a40c48428f98801b00340008016801b001c00683a70ca6002c00a8f6b1d1600ec001809722c2054419885ef04ce3c2a00ac01510e5005e0038015060e005c21785f4802f)) (q (ReplayFast.packedGroup 5 0x3c00080111a5e004c01b80028027004410f825d001e005473c801300024dba00ac00f00020044697800d0d32002c00f80fb1d6a165c02c83091d59004e00780011a5e03ec02b807f0ebe416c9658eb48023002c002c0050629003e00a82a701f6005c1d3801b0022004c2d3909f00a6087c12e8019001e002c174800d159639ec3778ad7018e2204121813b0775006e00b800104022a6a00bc0010402006c00b800323da0c2452a40178036005c000800f021a041c00582e9014a278c0068da304c61f94414855d15ae174c001833901a5006e5668017043e000410080a523da08fc1338b75140a1c2c31c890d1711005e10f8001002a0a9c009800f0402002c00f82e90046005c008800323da099c5ba8c8100520fa485f890d171e23ec3a090ca802f002c05280011b06028c2ec82e913c62b1c565814902c64d045698cc715ad005618a800a8027003c005801f00263984019800a8027002c00f800308da40ca007c0030002002c174800f002a0edc24a80f302ce004c0b44015840200048d38c81012a0b248f7400f8002002c00180230012007c17488b107f600c40078acd08c204743774013814a000413d400f80020212005c2f3001e3a2c00580551ed63da42cd83a70002351c07d8a2b0029003e007800b00aa3dac7b4859b074e00042438d4701f6004c00183c51daa35d41f486ad0a8e00e4490400f8002003c217400b80160004a21400b80022b34005800f8026003a005c00b1599004e00680012886008c10f80ef002e1c4c38c81210612004c1e290f91ed6252c7a488fb089a061200bc0012886121c24a8309078a06f43a386ba802b3b5400686990002351c07d842f1d16206c01a92c90b4242847ae8a090f22171c2b890670046111c1158f0a801b008c03b8873002a006c00b85d7170650b4006401b8002125418d8486802b21cc011807715b617d456589e3002a07b40ef81e10512125425e84a90c7241d45668ad321462b4200bc87306363da2006c02300ee0004274800d002a000c2eb8bc114260f1c1e29397097e0e1c3f08bb30f02203c0a5847308ae22da00ac02309d201dc56d85f513c6077c13187e113c600041e381a7002d003601184e9000212541e3400b885e0006000801500c6012404680470036002c16e86011691002e01580151dae0074085840d0042002c95384790af60342005c0150056007408580491d52006c031808d008e002c89a800d01f60094a32812d21ce060c15687691249009600a8049066200340b440218d7a002a00ec00b00ba1af200dc0150092002c015913500460fa400d805d135d006e085807123923b144d4823d0006) (ReplayFast.packedGroup 2 0xe09fc0058005001e002c00f8011000600344d480230012000438e80fb23da4dbc22380c91d0100360068011001600048f680130612003c75c8023088e000c9b78d2f006e007c75b8e950dd22e54065873f0e02208c2018086802700440008a9a8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29141 : (runProg 6 (evenMask 217) (s29141,get4 s29141 0) p29141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h84 h86 h88 h91 h94 h96 h98 h104 h106 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R (R Z7795 u116 116) u122 122),(R u1 Z3 1)⟩,⟨Z864,(R (R (R Z4940 u22 22) u76 76) u86 86),Z864,Z864⟩,⟨Z1958,(R Z5655 u96 96),Z1958,Z1958⟩,⟨(R u113 Z2739 113),(R Z7052 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z165,Z3884,Z165,Z165⟩,⟨Z1235,(R (R Z5085 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨Z2987,(R (R Z7195 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4259 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1406,(R (R Z5262 u84 84) u96 96),Z1406,Z1406⟩,⟨Z2350,(R Z6702 u116 116),Z2350,Z2350⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R (R Z7382 u40 40) u104 104) u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R (R (R Z7822 u40 40) u104 104) u122 122),(R u65 Z26 65)⟩,⟨Z940,(R Z4975 u76 76),Z940,Z940⟩,⟨Z2016,(R Z5739 u96 96),Z2016,Z2016⟩,⟨Z2790,(R Z7104 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z212 1),(R Z4052 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1285 u91 91),(R Z5140 u96 96),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2248,(R (R Z6323 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3082,(R Z7251 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4298 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5299 u84 84),Z1452,Z1452⟩,⟨(R u42 Z2367 42),(R (R Z6741 u40 40) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,Z4698,Z712,Z712⟩,⟨Z1814,(R (R Z5389 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2545 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7722 u94 94) u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7845 u122 122),(R u1 Z44 1)⟩,⟨Z990,(R Z5015 u76 76),Z990,Z990⟩,⟨(R Z2133 u106 106),Z5803,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2837 127),(R (R (R Z7130 u40 40) u98 98) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4116 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1302,Z5191,Z1302,Z1302⟩,⟨Z2274,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2274,Z2274⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7289 u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4370 u91 91),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1503,(R (R Z5323 u22 22) u86 86),Z1503,Z1503⟩,⟨(R Z2400 u106 106),(R (R Z6811 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3292 127),(R Z7595 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4770 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5413 u22 22) u86 86),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2633 113),(R Z6972 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,(R Z7742 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,(R Z5064 u84 84),Z1142,Z1142⟩,⟨(R u42 Z2150 42),Z6014,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7156 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z299 u86 86),Z4180,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1345,(R Z5225 u84 84),Z1345,Z1345⟩,⟨Z2326,(R (R Z6603 u40 40) u104 104),Z2326,Z2326⟩,⟨Z3177,(R Z7345 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z589,Z4510,Z589,Z589⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5350 u22 22) u86 86) u91 91),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2493,(R Z6839 u98 98),Z2493,Z2493⟩,⟨Z3352,(R (R Z7660 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z765 15),(R Z4917 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1919,(R Z5540 u96 96),Z1919,Z1919⟩,⟨Z2671,(R (R Z7009 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3616,(R Z7759 u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z8 1)⟩,⟨Z888,(R (R (R Z4944 u22 22) u76 76) u86 86),Z888,Z888⟩,⟨(R (R Z1971 u98 98) u104 104),Z5679,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2753,Z7062,Z2753,Z2753⟩⟩,⟨⟨(R Z189 u76 76),(R Z3976 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1247,(R Z5104 u96 96),Z1247,Z1247⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R Z7227 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4268 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1410,(R (R Z5266 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u42 Z2354 42),Z6715,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3237 63),(R Z7397 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4620,Z688,Z688⟩,⟨Z1770,(R (R Z5374 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2532 113),Z6870,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z965 u84 84) u91 91),(R (R Z4988 u76 76) u91 91),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R Z2027 u104 104),Z5753,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2800,Z7112,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z226 65),(R Z4076 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1289,Z5148,Z1289,Z1289⟩,⟨Z2252,Z6414,Z2252,Z2252⟩,⟨Z3087,(R Z7255 u98 98),Z3087,Z3087⟩⟩,⟨⟨Z455,(R (R Z4306 u22 22) u86 86),Z455,Z455⟩,⟨Z1470,(R Z5307 u84 84),Z1470,Z1470⟩,⟨Z2382,(R Z6747 u122 122),Z2382,Z2382⟩,⟨Z3264,(R Z7478 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u94 94),Z4710,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1820,(R (R Z5395 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u49 Z2549 49),(R Z6900 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R (R Z7727 u94 94) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1045 u22 22),(R Z5023 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2138 42),Z5869,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z2847 127),(R (R Z7134 u98 98) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,(R (R Z4128 u22 22) u86 86),Z275,Z275⟩,⟨Z1306,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1306,Z1306⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z6541 u40 40) u98 98) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),(R Z7296 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4436 u91 91),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,(R (R Z5331 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4789 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R (R Z5417 u22 22) u86 86),Z1871,Z1871⟩,⟨(R Z2645 u116 116),(R Z6981 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3577,(R (R Z7747 u98 98) u122 122),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R Z5071 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2154 42),Z6034,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u49 Z2930 49),(R Z7160 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z5232 u84 84),Z1394,Z1394⟩,⟨Z2330,(R (R Z6632 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3195,(R (R Z7352 u94 94) u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R Z5354 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2504 u104 104),(R Z6843 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3375,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨(R u49 Z2701 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3620,(R Z7764 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7804,(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1975 u98 98),(R Z5711 u96 96),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2775 u22 22),Z7074,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4000 u91 91),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1256,Z5114,Z1256,Z1256⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,⟨(R u127 Z3050 127),Z7236,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4276 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1414,(R Z5273 u84 84),Z1414,Z1414⟩,⟨(R u42 Z2359 42),(R (R Z6724 u40 40) u104 104),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3248 127),(R Z7445 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4640,Z693,Z693⟩,⟨Z1797,(R (R Z5379 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u113 Z2536 113),(R Z6878 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R (R Z7702 u94 94) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5003 u76 76) u96 96),Z973,Z973⟩,⟨(R u42 Z2084 42),Z5759,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2804 u86 86),(R (R Z7118 u94 94) u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4088 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,Z5155,Z1293,Z1293⟩,⟨(R u42 Z2256 42),(R Z6446 u122 122),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3096,(R (R Z7273 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4312 u22 22) u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1492,(R Z5312 u84 84),Z1492,Z1492⟩,⟨Z2389,Z6760,Z2389,Z2389⟩,⟨(R u63 Z3268 63),(R Z7567 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,(R (R Z5405 u22 22) u86 86),Z1827,Z1827⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z6914 u116 116),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3538,(R (R (R Z7734 u40 40) u98 98) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3828,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1065,(R Z5043 u76 76),Z1065,Z1065⟩,⟨(R u42 Z2142 42),Z5978,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2855,(R (R Z7145 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z286,Z4152,Z286,Z286⟩,⟨Z1317,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6558 u98 98) u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4460 u91 91),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R (R Z5339 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6828 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7642 u94 94) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4797 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R Z5519 u91 91),Z1894,Z1894⟩,⟨Z2656,(R (R (R Z6994 u40 40) u98 98) u104 104),Z2656,Z2656⟩,⟨Z3589,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1181,(R (R (R Z5075 u22 22) u86 86) u91 91),Z1181,Z1181⟩,⟨Z2189,(R Z6090 u116 116),Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z7168,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4220 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1398,(R (R Z5243 u84 84) u91 91),Z1398,Z1398⟩,⟨Z2341,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2341,Z2341⟩,⟨Z3200,(R (R Z7359 u98 98) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4550 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R (R Z5361 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6847 u98 98) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7675 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4931 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,(R (R Z5600 u91 91) u96 96),Z1932,Z1932⟩,⟨(R u49 Z2713 49),Z7022,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3639,(R (R Z7768 u98 98) u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R (R Z7816 u116 116) u122 122),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4955 u76 76) u96 96),Z917,Z917⟩,⟨(R Z2001 u40 40),(R Z5723 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2779 u22 22),(R Z7096 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1267,Z5134,Z1267,Z1267⟩,⟨(R u42 Z2244 42),(R (R Z6266 u40 40) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3071,(R Z7244 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4284 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5281 u84 84),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2363,Z6729,Z2363,Z2363⟩,⟨(R u127 Z3253 127),(R Z7449 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨Z1801,(R (R Z5384 u22 22) u86 86),Z1801,Z1801⟩,⟨Z2541,(R Z6883 u122 122),Z2541,Z2541⟩,⟨Z3495,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R Z7837 u116 116),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5009 u76 76) u96 96),Z980,Z980⟩,⟨Z2125,Z5778,Z2125,Z2125⟩,⟨(R u63 Z2814 63),(R Z7124 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),Z247,Z247⟩,⟨Z1297,Z5179,Z1297,Z1297⟩,⟨Z2260,(R Z6482 u116 116),Z2260,Z2260⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z7277 u40 40) u104 104) u122 122),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z502,Z4352,Z502,Z502⟩,⟨(R Z1496 u94 94),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2396 u106 106),Z6775,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z7587 u94 94) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4742 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1834,(R (R Z5409 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u49 Z2597 49),(R Z6936 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R (R Z7738 u98 98) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2146 42),Z5994,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7152 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z295,Z4172,Z295,Z295⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z5205 u22 22) u84 84) u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2314,(R (R Z6575 u40 40) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3164 127),Z7338,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨(R Z1526 u22 22),(R (R (R Z5343 u22 22) u86 86) u91 91),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2477,(R Z6834 u94 94),Z2477,Z2477⟩,⟨Z3328,(R Z7648 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4909 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,Z5531,Z1901,Z1901⟩,⟨Z2666,(R (R Z6998 u98 98) u116 116),Z2666,Z2666⟩,⟨Z3602,(R Z7755 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨(R u42 Z2968 42),(R (R Z7181 u40 40) u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4250 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,(R Z5249 u84 84),Z1402,Z1402⟩,⟨Z2345,(R (R (R Z6649 u40 40) u104 104) u122 122),Z2345,Z2345⟩,⟨(R Z3224 u122 122),(R (R Z7378 u40 40) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4580,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z7684 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4936 u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1942,(R Z5613 u91 91),Z1942,Z1942⟩,⟨(R u113 Z2731 113),(R Z7031 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3654,(R (R Z7780 u40 40) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R (R Z7797 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R Z885 u22 22),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1959,(R Z5659 u96 96),Z1959,Z1959⟩,⟨(R u113 Z2743 113),Z7056,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z174,Z3885,Z174,Z174⟩,⟨Z1236,(R (R Z5086 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2225,Z6186,Z2225,Z2225⟩,⟨Z3018,(R Z7216 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4262 u22 22) u86 86) u91 91),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,(R (R Z5263 u84 84) u96 96),Z1407,Z1407⟩,⟨Z2351,(R Z6709 u122 122),Z2351,Z2351⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7387 u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z671,Z4608,Z671,Z671⟩,⟨(R u42 Z1723 42),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2529 113),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,(R (R Z7691 u94 94) u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z941,(R Z4977 u76 76),Z941,Z941⟩,⟨Z2022,(R Z5749 u96 96),Z2022,Z2022⟩,⟨Z2791,(R Z7107 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1286,(R Z5144 u96 96),Z1286,Z1286⟩,⟨Z2249,(R Z6338 u116 116),Z2249,Z2249⟩,⟨Z3084,(R Z7252 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4300 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1454,(R Z5301 u84 84),Z1454,Z1454⟩,⟨Z2376,Z6742,Z2376,Z2376⟩,⟨(R u127 Z3260 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,Z4700,Z715,Z715⟩,⟨Z1815,(R (R Z5391 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u49 Z2546 49),Z6895,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3512,(R Z7723 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R (R Z7850 u116 116) u122 122),(R u1 Z45 1)⟩,⟨(R Z995 u24 24),(R Z5017 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2134 u106 106),Z5805,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2840 127),(R Z7131 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4120 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1303,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1303,Z1303⟩,⟨Z2276,(R (R Z6522 u94 94) u116 116),Z2276,Z2276⟩,⟨Z3124,(R Z7290 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z510 u106 106),(R Z4378 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1504,(R (R Z5325 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6818 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4775 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5414 u22 22) u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2634 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,(R Z7743 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z5068 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2151 42),(R Z6018 u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2912,(R (R (R Z7157 u40 40) u104 104) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨Z1350,(R Z5227 u84 84),Z1350,Z1350⟩,⟨Z2327,(R Z6618 u116 116),Z2327,Z2327⟩,⟨Z3184,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z590,Z4512,Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5351 u22 22) u86 86) u91 91),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2501 u104 104),(R Z6840 u98 98),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,(R (R Z7667 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,Z5546,Z1920,Z1920⟩,⟨Z2672,(R Z7013 u116 116),Z2672,Z2672⟩,⟨Z3617,(R (R Z7760 u98 98) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R (R Z7801 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R Z889 u22 22),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5704,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2756,(R Z7067 u122 122),Z2756,Z2756⟩⟩,⟨⟨(R Z190 u84 84),Z3980,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1248,Z5105,Z1248,Z1248⟩,⟨Z2236,Z6202,Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R (R Z7231 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1411,(R (R Z5267 u84 84) u96 96),Z1411,Z1411⟩,⟨(R u42 Z2355 42),(R Z6720 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3238 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨Z1788,(R (R Z5376 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u113 Z2533 113),(R Z6871 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7828 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z4989 u76 76) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),Z5755,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2801 u86 86),Z7114,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4080 u76 76) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1290,Z5151,Z1290,Z1290⟩,⟨(R u42 Z2253 42),(R (R Z6422 u40 40) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3091,(R (R Z7256 u98 98) u122 122),Z3091,Z3091⟩⟩,⟨⟨Z459,(R (R Z4308 u22 22) u86 86),Z459,Z459⟩,⟨Z1471,(R Z5308 u84 84),Z1471,Z1471⟩,⟨Z2383,(R Z6753 u94 94),Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R Z7485 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4712,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1821,(R (R Z5396 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u49 Z2550 49),Z6901,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3522,(R (R Z7729 u94 94) u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R Z5025 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2139 42),Z5919,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z2849 127),(R Z7135 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z277,(R Z4140 u91 91),Z277,Z277⟩,⟨Z1307,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1307,Z1307⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z6542 u40 40) u98 98) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R Z7297 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4440 u91 91),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1512,(R (R Z5336 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7637 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4790 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R (R Z5432 u91 91) u96 96),Z1873,Z1873⟩,⟨Z2652,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2652,Z2652⟩,⟨Z3578,(R (R (R Z7748 u40 40) u98 98) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R Z5072 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2155 42),Z6054,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u49 Z2932 49),(R Z7162 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1395,(R Z5234 u84 84),Z1395,Z1395⟩,⟨Z2331,(R (R Z6634 u40 40) u104 104),Z2331,Z2331⟩,⟨Z3196,(R Z7354 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z5355 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2505 u104 104),(R Z6844 u98 98),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3378,(R (R Z7671 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4927 u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1929,Z5555,Z1929,Z1929⟩,⟨(R u49 Z2705 49),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3632,(R (R Z7765 u98 98) u122 122),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7811 u122 122),(R u65 Z19 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5713 u96 96),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2776 u22 22),(R (R Z7075 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z194,Z4004,Z194,Z194⟩,⟨Z1257,(R Z5115 u91 91),Z1257,Z1257⟩,⟨Z2241,(R Z6222 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R (R Z7238 u94 94) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4278 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,(R Z5274 u84 84),Z1416,Z1416⟩,⟨(R u42 Z2360 42),Z6726,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3249 127),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4648,Z694,Z694⟩,⟨Z1798,(R (R Z5380 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u113 Z2537 113),(R Z6880 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u1 Z37 1)⟩,⟨Z974,(R (R Z5004 u76 76) u96 96),Z974,Z974⟩,⟨(R u42 Z2087 42),Z5760,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z2805 u86 86),(R (R (R Z7121 u40 40) u94 94) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4092 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1294,Z5160,Z1294,Z1294⟩,⟨(R u42 Z2257 42),(R Z6454 u98 98),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3097,(R (R Z7274 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u42 Z478 42),(R Z4320 u91 91),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1493,(R (R Z5313 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2390,Z6762,Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R (R Z7571 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4726,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R (R Z5406 u22 22) u86 86),Z1828,Z1828⟩,⟨Z2594,(R Z6922 u98 98),Z2594,Z2594⟩,⟨Z3540,(R Z7735 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R Z1070 u86 86),(R Z5045 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2143 42),Z5982,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2859,Z7148,Z2859,Z2859⟩⟩,⟨⟨Z288,Z4156,Z288,Z288⟩,⟨Z1322,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1322,Z1322⟩,⟨Z2295,(R Z6562 u98 98),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7332 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4464 u91 91),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R Z1521 u22 22),(R (R (R Z5340 u22 22) u86 86) u91 91),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2454,(R (R Z6829 u94 94) u98 98),Z2454,Z2454⟩,⟨Z3324,(R (R (R Z7645 u40 40) u98 98) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4798 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,Z5522,Z1896,Z1896⟩,⟨Z2658,(R Z6995 u98 98),Z2658,Z2658⟩,⟨Z3591,(R (R (R Z7752 u40 40) u98 98) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨(R u88 Z1218 88),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2211,Z6102,Z2211,Z2211⟩,⟨(R u113 Z2956 113),(R Z7169 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4222 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1399,(R (R Z5244 u84 84) u91 91),Z1399,Z1399⟩,⟨Z2342,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2342,Z2342⟩,⟨Z3201,(R Z7360 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4556,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,(R (R Z5362 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7677 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4933 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R (R Z5605 u91 91) u96 96),Z1933,Z1933⟩,⟨(R u49 Z2718 49),Z7023,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7817 u122 122),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4966 u76 76) u91 91),Z922,Z922⟩,⟨(R Z2002 u40 40),(R Z5724 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2781,(R Z7097 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z201 1),Z4036,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,Z5135,Z1268,Z1268⟩,⟨(R u42 Z2245 42),Z6302,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3073,(R (R Z7245 u94 94) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4290 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R Z5282 u84 84),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2364,Z6736,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨Z1808,(R (R Z5386 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2542 49),Z6889,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R Z7839 u122 122),(R u1 Z41 1)⟩,⟨Z984,(R (R Z5010 u76 76) u96 96),Z984,Z984⟩,⟨Z2128,Z5783,Z2128,Z2128⟩,⟨(R u63 Z2815 63),(R (R Z7125 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z262,(R Z4106 u76 76),Z262,Z262⟩,⟨Z1298,Z5183,Z1298,Z1298⟩,⟨Z2261,(R Z6490 u122 122),Z2261,Z2261⟩,⟨(R (R Z3119 u116 116) u122 122),Z7279,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z506 u76 76),Z4356,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5317 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2397 u106 106),Z6777,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),(R Z7589 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4747 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1838,(R (R Z5410 u22 22) u86 86),Z1838,Z1838⟩,⟨(R u49 Z2598 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3555,(R Z7739 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R Z5059 u84 84),Z1075,Z1075⟩,⟨(R u42 Z2147 42),Z5998,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7153 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u86 86),Z4174,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5206 u22 22) u84 84) u86 86),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2316,Z6578,Z2316,Z2316⟩,⟨(R u127 Z3165 127),Z7341,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,Z4484,Z580,Z580⟩,⟨Z1553,(R (R (R Z5346 u22 22) u86 86) u91 91),Z1553,Z1553⟩,⟨(R Z2478 u40 40),(R Z6835 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3335,(R (R Z7651 u98 98) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4910 u76 76) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1905,(R Z5532 u96 96),Z1905,Z1905⟩,⟨Z2667,(R Z6999 u98 98),Z2667,Z2667⟩,⟨Z3613,(R (R Z7756 u98 98) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5082 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2218,(R (R Z6143 u40 40) u104 104),Z2218,Z2218⟩,⟨(R u42 Z2977 42),Z7184,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z353,(R Z4252 u84 84),Z353,Z353⟩,⟨Z1403,(R (R Z5258 u84 84) u96 96),Z1403,Z1403⟩,⟨Z2347,(R (R (R Z6650 u40 40) u104 104) u122 122),Z2347,Z2347⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7379 u40 40) u104 104),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4584,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6861,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7685 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,(R Z5630 u91 91),Z1943,Z1943⟩,⟨(R u113 Z2732 113),(R Z7043 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R (R Z7798 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z886 u22 22),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1960,(R Z5660 u96 96),Z1960,Z1960⟩,⟨(R u113 Z2744 113),(R Z7057 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z180,Z3886,Z180,Z180⟩,⟨Z1239,(R (R Z5087 u22 22) u86 86),Z1239,Z1239⟩,⟨Z2229,(R Z6190 u94 94),Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R (R Z7220 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4264 u22 22) u86 86) u91 91),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1408,(R (R Z5264 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2352,Z6713,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7392 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z681,Z4612,Z681,Z681⟩,⟨Z1735,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2530 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R (R Z7692 u94 94) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7825 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z962,(R (R (R Z4980 u76 76) u91 91) u96 96),Z962,Z962⟩,⟨(R Z2024 u104 104),(R Z5750 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2793,(R Z7108 u98 98),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1287 u91 91),(R Z5145 u96 96),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2250,Z6402,Z2250,Z2250⟩,⟨Z3085,(R Z7253 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4302 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1455,(R Z5302 u84 84),Z1455,Z1455⟩,⟨Z2377,Z6744,Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R (R Z7472 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4706,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1817,(R (R Z5393 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6898 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R (R Z7724 u94 94) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R Z7851 u122 122),(R u65 Z62 65)⟩,⟨Z1023,(R Z5019 u76 76),Z1023,Z1023⟩,⟨Z2135,Z5807,Z2135,Z2135⟩,⟨(R u127 Z2841 127),(R Z7132 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4124 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1304,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1304,Z1304⟩,⟨Z2285,(R Z6534 u98 98),Z2285,Z2285⟩,⟨(R u63 Z3127 63),(R (R Z7291 u116 116) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4410,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1506,(R (R (R Z5327 u22 22) u86 86) u91 91),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6819 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4787 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5415 u22 22) u86 86),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z6976,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R (R Z7745 u98 98) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z5069 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2152 42),Z6022,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u49 Z2920 49),Z7158,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z5230 u84 84),Z1364,Z1364⟩,⟨Z2328,(R (R Z6630 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3190,(R Z7348 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z591,(R Z4534 u96 96),Z591,Z591⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2502 u104 104),(R (R (R Z6841 u40 40) u98 98) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3359,(R (R Z7668 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4923 u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,Z5547,Z1922,Z1922⟩,⟨Z2673,(R (R Z7016 u40 40) u104 104),Z2673,Z2673⟩,⟨Z3618,(R (R Z7762 u98 98) u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R (R (R Z7802 u40 40) u104 104) u122 122),(R u1 Z12 1)⟩,⟨Z910,(R (R (R Z4947 u22 22) u76 76) u86 86),Z910,Z910⟩,⟨(R (R Z1973 u98 98) u104 104),Z5706,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2767,Z7069,Z2767,Z2767⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3986 u22 22) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1251,Z5111,Z1251,Z1251⟩,⟨Z2237,(R (R Z6206 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3045 127),Z7233,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1412,(R Z5268 u84 84),Z1412,Z1412⟩,⟨Z2357,(R Z6721 u98 98),Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R Z7436 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z4632,Z690,Z690⟩,⟨Z1789,(R (R Z5377 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R Z6873 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R (R Z7829 u40 40) u104 104) u122 122),(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4991 u76 76) u96 96),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2029,Z5757,Z2029,Z2029⟩,⟨(R Z2802 u86 86),(R Z7115 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,Z5153,Z1291,Z1291⟩,⟨(R u42 Z2254 42),(R (R Z6423 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3094,(R (R Z7258 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4310 u22 22) u86 86),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1490,(R Z5309 u84 84),Z1490,Z1490⟩,⟨Z2384,(R Z6754 u98 98),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R (R Z7487 u116 116) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4716,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1822,(R (R Z5403 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u49 Z2551 49),(R Z6907 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,(R (R (R Z7731 u94 94) u116 116) u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1048 u22 22),(R Z5027 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2140 42),Z5962,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z2850 127),(R (R Z7136 u98 98) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z282,Z4142,Z282,Z282⟩,⟨Z1308,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1308,Z1308⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z6543 u40 40) u98 98) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7300 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4452 u91 91),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,(R (R Z5337 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6825,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7639 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4795 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1874,Z5464,Z1874,Z1874⟩,⟨Z2654,(R Z6992 u98 98),Z2654,Z2654⟩,⟨Z3579,(R (R (R Z7749 u40 40) u98 98) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2156 42),(R Z6062 u98 98),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2952 113),(R Z7166 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4204 u84 84) u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1396,(R (R (R Z5236 u84 84) u91 91) u96 96),Z1396,Z1396⟩,⟨Z2338,(R (R Z6635 u40 40) u104 104),Z2338,Z2338⟩,⟨Z3197,(R (R (R Z7355 u40 40) u98 98) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4544 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R (R Z5359 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R (R Z6845 u98 98) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R (R (R Z7672 u40 40) u104 104) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4928 u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,Z5577,Z1930,Z1930⟩,⟨(R u49 Z2706 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R (R Z7766 u98 98) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z7812 u116 116),(R u65 Z20 65)⟩,⟨(R Z914 u84 84),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,(R Z5714 u96 96),Z1977,Z1977⟩,⟨(R Z2777 u22 22),(R Z7079 u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z4016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1259,(R Z5127 u96 96),Z1259,Z1259⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R (R (R Z7241 u40 40) u94 94) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4280 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R Z5275 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u42 Z2361 42),Z6727,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3250 127),(R Z7447 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4680,Z695,Z695⟩,⟨Z1799,(R (R Z5381 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2538 113),(R Z6881 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,Z7833,(R u1 Z38 1)⟩,⟨Z978,(R (R Z5006 u76 76) u96 96),Z978,Z978⟩,⟨(R u42 Z2089 42),Z5775,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2806,(R Z7122 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1295,Z5161,Z1295,Z1295⟩,⟨(R u42 Z2258 42),Z6462,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3107,(R (R (R Z7275 u40 40) u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z480,Z4336,Z480,Z480⟩,⟨(R Z1494 u94 94),(R (R (R Z5314 u22 22) u86 86) u91 91),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2394,(R Z6768 u94 94),Z2394,Z2394⟩,⟨(R u63 Z3270 63),(R Z7577 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1832,(R (R Z5407 u22 22) u86 86),Z1832,Z1832⟩,⟨(R u49 Z2595 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3542,(R Z7736 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R Z5052 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2144 42),(R Z5986 u94 94),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2860,(R Z7149 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z291,Z4160,Z291,Z291⟩,⟨Z1328,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1328,Z1328⟩,⟨Z2300,(R (R Z6566 u98 98) u122 122),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z567,(R Z4468 u91 91),Z567,Z567⟩,⟨(R Z1522 u22 22),(R (R (R (R Z5341 u22 22) u86 86) u91 91) u96 96),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2475 u40 40),(R Z6830 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,(R Z7646 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z758,Z4859,Z758,Z758⟩,⟨Z1899,Z5528,Z1899,Z1899⟩,⟨Z2664,(R Z6996 u98 98),Z2664,Z2664⟩,⟨Z3598,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5078 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2212,Z6111,Z2212,Z2212⟩,⟨(R u113 Z2958 113),(R (R Z7171 u116 116) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4234 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R (R Z5245 u84 84) u91 91),Z1400,Z1400⟩,⟨Z2343,(R (R Z6646 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3211,(R (R Z7361 u98 98) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z648 79),Z4568,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),Z6851,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3397,(R Z7679 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4934 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,(R (R Z5606 u91 91) u96 96),Z1934,Z1934⟩,⟨(R u49 Z2719 49),(R Z7026 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R (R Z7777 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R (R Z7819 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z934,(R (R Z4968 u76 76) u96 96),Z934,Z934⟩,⟨Z2003,(R Z5730 u96 96),Z2003,Z2003⟩,⟨Z2782,Z7099,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1282 u91 91),Z5137,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2246 42),(R Z6310 u98 98),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3075,(R (R Z7247 u94 94) u122 122),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4294 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5283 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u42 Z2365 42),(R Z6737 u94 94),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3256 127),(R Z7451 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4694,Z708,Z708⟩,⟨Z1812,(R (R Z5387 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u49 Z2543 49),(R Z6891 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R (R Z7841 u116 116) u122 122),(R u1 Z42 1)⟩,⟨Z985,(R (R Z5011 u76 76) u96 96),Z985,Z985⟩,⟨(R Z2130 u106 106),Z5784,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z2826 63),(R (R Z7127 u94 94) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4108 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1299,Z5189,Z1299,Z1299⟩,⟨Z2262,(R (R Z6494 u94 94) u98 98),Z2262,Z2262⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7282 u122 122),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4360,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1499,(R (R Z5318 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2398,(R Z6783 u98 98),Z2398,Z2398⟩,⟨(R u63 Z3274 63),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4752 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1840 u40 40),(R (R Z5411 u22 22) u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2610 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R (R Z7740 u98 98) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R Z5061 u84 84),Z1129,Z1129⟩,⟨(R u42 Z2148 42),(R (R Z6002 u40 40) u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u88 Z2889 88),(R (R Z7154 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z297 u86 86),Z4176,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5207 u22 22) u84 84) u86 86),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2318,(R Z6590 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7342 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,Z4500,Z587,Z587⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5348 u22 22) u86 86) u91 91),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),(R (R Z6836 u94 94) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3341,(R (R Z7653 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z763 15),(R Z4911 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1906,(R Z5538 u96 96),Z1906,Z1906⟩,⟨Z2669,(R (R Z7000 u98 98) u122 122),Z2669,Z2669⟩,⟨Z3614,(R Z7757 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5083 u22 22) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2219,(R (R Z6144 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u42 Z2979 42),Z7186,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z354,(R (R Z4254 u22 22) u86 86),Z354,Z354⟩,⟨Z1404,(R (R Z5259 u84 84) u96 96),Z1404,Z1404⟩,⟨Z2348,(R (R (R Z6651 u40 40) u104 104) u122 122),Z2348,Z2348⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R (R Z7380 u40 40) u104 104) u116 116),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4592,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R (R Z7686 u116 116) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,(R Z5650 u91 91),Z1944,Z1944⟩,⟨(R u113 Z2733 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3677,(R Z7788 u116 116),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R (R Z7799 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1970,Z5667,Z1970,Z1970⟩,⟨(R u113 Z2745 113),(R Z7058 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3950,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1242,Z5103,Z1242,Z1242⟩,⟨Z2230,(R Z6194 u98 98),Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R Z7226 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4266 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1409,(R (R Z5265 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u42 Z2353 42),Z6714,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3233 63),(R Z7395 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z685,Z4616,Z685,Z685⟩,⟨Z1765,(R (R Z5373 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R (R Z7693 u94 94) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R (R (R Z7826 u40 40) u104 104) u122 122),(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4983 u76 76) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2025 u104 104),(R Z5751 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2796,(R (R Z7111 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4072 u76 76) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1288,(R Z5147 u96 96),Z1288,Z1288⟩,⟨Z2251,(R Z6410 u98 98),Z2251,Z2251⟩,⟨Z3086,(R (R Z7254 u98 98) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4304 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1456,(R Z5303 u84 84),Z1456,Z1456⟩,⟨Z2378,Z6746,Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4708,Z719,Z719⟩,⟨Z1818,(R (R Z5394 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u49 Z2548 49),Z6899,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3519,(R (R Z7726 u94 94) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R (R Z7852 u116 116) u122 122),(R u65 Z63 65)⟩,⟨(R Z1044 u22 22),(R Z5020 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2137 42),Z5858,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z2846 127),(R Z7133 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4126 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1305,(R (R (R (R Z5195 u22 22) u84 84) u86 86) u91 91),Z1305,Z1305⟩,⟨(R Z2289 u106 106),(R Z6538 u98 98),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7292 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R Z4428 u91 91) u96 96),Z512,Z512⟩,⟨Z1507,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6822 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5416 u22 22) u86 86),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z6978,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7746 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z5070 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2153 42),(R Z6026 u122 122),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u49 Z2921 49),Z7159,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z5231 u84 84),Z1366,Z1366⟩,⟨Z2329,(R (R Z6631 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3194,(R (R Z7350 u94 94) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z618,(R Z4538 u96 96),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5353 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2503,(R Z6842 u98 98),Z2503,Z2503⟩,⟨Z3372,(R (R Z7669 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4924 u76 76) u84 84) u91 91),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5548,Z1923,Z1923⟩,⟨Z2700,(R (R Z7017 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3619,(R (R Z7763 u98 98) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7803,(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1974 u104 104),(R Z5708 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,(R Z7072 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3992,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1254,Z5112,Z1254,Z1254⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨(R u127 Z3049 127),Z7234,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4274 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1413,(R Z5271 u84 84),Z1413,Z1413⟩,⟨Z2358,Z6723,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z7444 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4636,Z691,Z691⟩,⟨Z1796,(R (R Z5378 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2535 113),(R Z6875 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z7700 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z34 65)⟩,⟨Z972,(R (R Z5002 u76 76) u96 96),Z972,Z972⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R Z2803 u86 86),(R Z7117 u122 122),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4086 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z5154,Z1292,Z1292⟩,⟨(R u42 Z2255 42),Z6442,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3095,(R (R Z7265 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4311 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1491,(R Z5311 u84 84),Z1491,Z1491⟩,⟨Z2388,(R (R Z6757 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u63 Z3267 63),(R Z7488 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4720,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1826,(R (R Z5404 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u113 Z2574 113),(R (R Z6910 u40 40) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3536,(R Z7733 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,(R Z5034 u76 76),Z1063,Z1063⟩,⟨(R u42 Z2141 42),Z5970,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z2852 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,(R Z4146 u96 96),Z284,Z284⟩,⟨Z1316,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1316,Z1316⟩,⟨(R Z2293 u76 76),(R (R (R Z6544 u40 40) u98 98) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3152 127),(R Z7321 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4456 u91 91),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R (R Z5338 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6826 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R Z7640 u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4796 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R (R Z5510 u91 91) u96 96),Z1893,Z1893⟩,⟨Z2655,(R Z6993 u98 98),Z2655,Z2655⟩,⟨Z3585,(R (R (R Z7750 u40 40) u98 98) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u88 Z1162 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2159 42),(R (R Z6075 u40 40) u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u113 Z2953 113),(R Z7167 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4218 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1397,(R (R Z5239 u84 84) u91 91),Z1397,Z1397⟩,⟨Z2339,(R (R Z6639 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3198,(R Z7356 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),(R (R Z5360 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6846 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,Z7674,Z3392,Z3392⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4929 u76 76) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1931,(R Z5589 u91 91),Z1931,Z1931⟩,⟨(R u49 Z2707 49),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R (R (R Z7767 u98 98) u116 116) u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7814 u122 122),(R u65 Z21 65)⟩,⟨(R Z915 u86 86),(R (R Z4953 u76 76) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1989,(R Z5715 u96 96),Z1989,Z1989⟩,⟨(R Z2778 u22 22),Z7095,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z4020,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1260,Z5129,Z1260,Z1260⟩,⟨(R u42 Z2243 42),(R Z6230 u122 122),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3068 u91 91),(R Z7243 u94 94),(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4282 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5276 u84 84),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2362,(R Z6728 u116 116),Z2362,Z2362⟩,⟨(R u127 Z3252 127),(R Z7448 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨Z1800,(R (R Z5382 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2540 113),(R (R Z6882 u116 116) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7836 u122 122),(R u1 Z39 1)⟩,⟨Z979,(R (R Z5008 u76 76) u96 96),Z979,Z979⟩,⟨Z2099,Z5777,Z2099,Z2099⟩,⟨(R u63 Z2808 63),(R Z7123 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z244,(R Z4100 u76 76),Z244,Z244⟩,⟨Z1296,Z5164,Z1296,Z1296⟩,⟨Z2259,(R (R Z6466 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3116,(R (R Z7276 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z491,Z4348,Z491,Z491⟩,⟨(R Z1495 u94 94),(R (R Z5315 u22 22) u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2395 u106 106),(R (R Z6772 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3271 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1833,(R (R Z5408 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u49 Z2596 49),(R Z6929 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3543,(R Z7737 u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z5054 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2145 42),(R Z5990 u98 98),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2880 u40 40),Z7150,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z4170,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5204 u22 22) u84 84) u86 86),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2312,(R (R Z6574 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z7337,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,(R Z4470 u96 96),Z576,Z576⟩,⟨(R Z1525 u22 22),(R (R (R Z5342 u22 22) u86 86) u91 91),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2476 u40 40),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3327,(R Z7647 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,Z5529,Z1900,Z1900⟩,⟨Z2665,(R Z6997 u98 98),Z2665,Z2665⟩,⟨Z3601,(R Z7754 u98 98),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5079 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2214,(R Z6130 u98 98),Z2214,Z2214⟩,⟨(R Z2961 u122 122),(R Z7177 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4242 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R Z5248 u84 84),Z1401,Z1401⟩,⟨Z2344,(R (R Z6647 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3217,(R (R Z7370 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),Z4576,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5364 u22 22) u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6855 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7682 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4935 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,(R Z5608 u91 91),Z1941,Z1941⟩,⟨(R u113 Z2727 113),(R Z7030 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3644,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R Z7821 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z935,(R Z4969 u76 76),Z935,Z935⟩,⟨Z2015,(R Z5731 u96 96),Z2015,Z2015⟩,⟨Z2787,(R (R Z7100 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1283 u91 91),(R Z5139 u96 96),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨Z2247,Z6314,Z2247,Z2247⟩,⟨Z3079,(R (R (R Z7250 u40 40) u98 98) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4296 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5284 u84 84),Z1447,Z1447⟩,⟨(R u42 Z2366 42),(R Z6738 u98 98),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3257 127),(R (R Z7452 u98 98) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,Z4696,Z710,Z710⟩,⟨Z1813,(R (R Z5388 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u49 Z2544 49),Z6893,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z7719 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7842 u122 122),(R u1 Z43 1)⟩,⟨Z986,(R Z5012 u76 76),Z986,Z986⟩,⟨(R Z2131 u106 106),Z5785,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2834 127),(R Z7129 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z269,(R Z4112 u76 76),Z269,Z269⟩,⟨Z1301,Z5190,Z1301,Z1301⟩,⟨Z2273,(R Z6498 u94 94),Z2273,Z2273⟩,⟨(R Z3122 u116 116),(R Z7287 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4368,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1501,(R (R Z5321 u22 22) u86 86),Z1501,Z1501⟩,⟨(R Z2399 u106 106),(R (R Z6786 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3291 127),(R Z7592 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1853,(R (R Z5412 u22 22) u86 86),Z1853,Z1853⟩,⟨(R u113 Z2632 113),(R Z6971 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R Z5063 u84 84),Z1141,Z1141⟩,⟨(R u42 Z2149 42),Z6006,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u88 Z2900 88),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z298 u86 86),Z4178,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1343,(R (R Z5224 u84 84) u96 96),Z1343,Z1343⟩,⟨Z2319,(R Z6598 u122 122),Z2319,Z2319⟩,⟨Z3175,(R (R Z7343 u94 94) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z588,Z4504,Z588,Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5349 u22 22) u86 86) u91 91),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2492,(R (R Z6838 u94 94) u122 122),Z2492,Z2492⟩,⟨Z3351,Z7655,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z764 15),(R Z4915 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1918,(R Z5539 u96 96),Z1918,Z1918⟩,⟨Z2670,(R (R Z7002 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3615,(R (R Z7758 u98 98) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5084 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨(R u42 Z2981 42),Z7194,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4258 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1405,(R (R Z5260 u84 84) u96 96),Z1405,Z1405⟩,⟨(R u42 Z2349 42),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3227 u94 94),(R (R Z7381 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R (R Z7688 u94 94) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4939 u22 22) u76 76) u86 86) u91 91),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1945 u40 40),(R Z5654 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2738 113),Z7047,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R Z7791 u116 116),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29141 ok29141)
