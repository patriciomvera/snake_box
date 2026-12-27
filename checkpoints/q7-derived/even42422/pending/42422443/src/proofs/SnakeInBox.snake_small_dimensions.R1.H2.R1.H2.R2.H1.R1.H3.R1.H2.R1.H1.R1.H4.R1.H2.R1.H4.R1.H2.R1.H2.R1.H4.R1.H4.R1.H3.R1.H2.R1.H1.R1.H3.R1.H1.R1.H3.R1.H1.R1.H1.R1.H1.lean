import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 9003056058540317540434) (lf 90117)) (node (lf 1400875) (lf 8855419056655101018196) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1004423677276291154) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 7748524305053594992660) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301985295) (lf 136349106503696) (lf 5301985295) (lf 5301985295)) (node (lf 7583703081) (lf 108864469516300) (lf 7583703081) (lf 7583703081)) (node (lf 8191345281055680184474) (lf 91262686642184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 107759387836452) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376981) (lf 7822347321140702724136) (lf 12416376981) (lf 12416376981)) (node (lf 139100906021037) (lf 122609640030244) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 81367081844748) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 936849882931986480) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 116560447045686) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 1004410481391730744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 114356457701388) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 882806689282687032) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 14965571592) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 1099005865245966440) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 8117513229723985657876) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072140) (lf 123155772080156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 1004396185324437524) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 114354578391048) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 115455969345572) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 1409068) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253529661472) (lf 1004423674323501094) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16443580645) (lf 103358119837708) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 936856480001851440) (lf 3178765) (lf 3178765))) (node (node (lf 1315106069726666756) (lf 138552290541646) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1712209) (lf 990899676537126980) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 891794094777729044) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 9003002003250161090620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79187223900077411688054791) (lf 9150341744470226436112) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 59926403915789) (lf 111057050353672) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650899) (lf 127550328242184) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393833) (lf 91266713174052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 936830092729516052) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 1098981670956531720) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 7748515307749944885286) (lf 974943) (lf 974943))) (node (node (lf 103914654638229) (lf 131952938975276) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 105015708942384) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 97859890708492) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 1098989367538040880) (lf 3522845) (lf 3522845))) (node (node (lf 1035923583082487942) (lf 123157785346106) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131956429430990) (lf 1004418178912763974) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 846758097833033748) (lf 62129722499121) (lf 62129722499121)) (node (lf 3473751) (lf 9002920943954426413126) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 134153237331976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354475983060) (lf 81371108376584) (lf 136354475983060) (lf 136354475983060)) (node (lf 136905641238713) (lf 127550328537124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295408787) (lf 1376296) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393259) (lf 122606955348004) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 1098989367538040840) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958079) (lf 891806191956049962) (lf 1958079) (lf 1958079))) (node (node (lf 10551960966120767406094) (lf 1425454) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1477237857751449668) (lf 122610311200816) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 136905372803241) (lf 945859281344233484) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506479) (lf 9002839868166017318962) (lf 3506479) (lf 3506479))) (node (node (lf 57727649128485) (lf 123159664394326) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470512453668838203410) (lf 990902975072010314) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255332435) (lf 828743702544842772) (lf 8255332435) (lf 8255332435)) (node (lf 3162467) (lf 8560280153176907939914) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 1098999263142969436) (lf 155659)) (node (lf 102816082665643) (lf 12818571276) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 115455969452114) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 9002902902068126203924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 92369446043676) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 122609640030220) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 990883183660941320) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1098987168514752548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1515669) (lf 8265096200508301541416) (lf 1515669) (lf 1515669)) (node (lf 138551150198956) (lf 127550328922148) (lf 138551150198956) (lf 138551150198956)) (node (lf 133056612319460) (lf 891794094777597964) (lf 133056612319460) (lf 133056612319460)) (node (lf 3162371) (lf 101162317971504) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 116560715481146) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300559) (lf 990896933999181884) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 115455969345548) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 891813888537444408) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 14965669896) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416725) (lf 81365202731016) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 8560280123490093989908) (lf 7986667575) (lf 7986667575))) (node (node (lf 13959831694) (lf 119857237147676) (lf 13959831694) (lf 13959831694)) (node (lf 11437512781245968597014) (lf 801722103908155412) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103322218715) (lf 7248150536) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 1098999263142838308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 1098983323579875366) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 114354578292748) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 107759387836464) (lf 3326221) (lf 3326221))) (node (node (lf 10847144907794660253702) (lf 138552827412566) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192783) (lf 1044957722250641476) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 990873288056274964) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 8560181070686570725444) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 7600833256674315042832) (lf 13355901063) (lf 13355901063)) (node (lf 1417386) (lf 115461539381256) (lf 1417386) (lf 1417386)) (node (lf 135804116066455) (lf 765693303332175880) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 945849385739436068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 7895981175048344272936) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 990873288258060308) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 990899676335603720) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 8560280133385698639910) (lf 2105591) (lf 2105591))) (node (node (lf 846764701413228692) (lf 8265096202707324796972) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 126458200121478) (lf 107758515421232) (lf 126458200121478) (lf 126458200121478)) (node (lf 66528037642343) (lf 108856349163532) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 114356457701424) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 119860592590926) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 1044943978019749958) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074449) (lf 936830091722620948) (lf 132507192074449) (lf 132507192074449)) (node (lf 3178845) (lf 8560235114981610897478) (lf 3178845) (lf 3178845)))) (node (node (node (lf 909820593553129611) (lf 123154966773776) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8781505959233624260750) (lf 122605478772748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 3221520392) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018041) (lf 882806686598234148) (lf 17249018041) (lf 17249018041))) (node (node (lf 954848892909928580) (lf 131952670539816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 105015977410596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 1098992666072973320) (lf 17248821457) (lf 17248821457)) (node (lf 8658067569) (lf 990885383758381098) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 123156980039726) (lf 1564833) (lf 1564833)) (node (lf 1486237360290619402) (lf 14966161456) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1117024664621465768) (lf 891820483057057804) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359031) (lf 9002947954557074407474) (lf 3359031) (lf 3359031))) (node (node (lf 31339370061833) (lf 123159932829786) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605361377491) (lf 111057922941002) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 7453331363877431509012) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 1098989367538319434) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 12817891336) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916693) (lf 1044956066809110620) (lf 14295916693) (lf 14295916693)) (node (lf 139104664461525) (lf 8560199058696801173524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 8264916049926136627228) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 127558314950668) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 990885382684229640) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 1098989367538040868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 8855446054063609479208) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 105014500917286) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 990873288056143884) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 936852081955274800) (lf 3260675) (lf 3260675))) (node (node (lf 15100813469) (lf 1753174) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 1004411581708681284) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314407980) (lf 1098999263142838284) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 9002956965054864048184) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 6346436645261274316816) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 105015977410568) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 3221323784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 9003056024455457079316) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 7896134290838605381660) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 882786897200971796) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 891813885987192840) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 828753594659766310) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 8264961094718503436332) (lf 51131384569877) (lf 51131384569877)) (node (lf 125358554259588) (lf 891817740988891178) (lf 125358554259588) (lf 125358554259588)) (node (lf 6912794663) (lf 7248052236) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 945864778902454320) (lf 3178773) (lf 3178773))) (node (node (lf 127005338443943) (lf 113261912113206) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223377) (lf 1098986069003329604) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 747678905225494548) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 8117513256112264724548) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2751602697) (lf 9297933711458680799248) (lf 2751602697) (lf 2751602697)) (node (lf 1433647) (lf 120952655151112) (lf 1433647) (lf 1433647)) (node (lf 1761493) (lf 846758097832804360) (lf 1761493) (lf 1761493)) (node (lf 136905775554793) (lf 101158828245028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 9297933724652820332584) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1044957719029415956) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 936857579513495560) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 846770192460939306) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651873428) (lf 8855419034664868462636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4765294601) (lf 122609103093808) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 127550328537100) (lf 8121032745) (lf 8121032745)) (node (lf 3326245) (lf 115455969345584) (lf 3326245) (lf 3326245))) (node (node (lf 31339370061863) (lf 138552290541646) (lf 31339370061863) (lf 31339370061863)) (node (lf 63227757764691) (lf 108858899685446) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507124957392) (lf 81371108605972) (lf 132507124957392) (lf 132507124957392)) (node (lf 3342685) (lf 9003056051943247773766) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9887652990688889487364) (lf 7896026197850478526480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 12818186252) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139091) (lf 108856349065224) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 101162317971492) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 102265856147496) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 108864469516324) (lf 4094124077) (lf 4094124077)) (node (lf 876645) (lf 1098993765584617480) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 990889780730806320) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 116559910174766) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 1004410480989077554) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 108858899480588) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 7453331383668640809016) (lf 3277113) (lf 3277113))) (node (node (lf 89464347826477860678582280) (lf 138553498501216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970819895442) (lf 1004418179583852624) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315731) (lf 846758101054357524) (lf 16846315731) (lf 16846315731)) (node (lf 3309933) (lf 9002956978249003581520) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 80273610948740) (lf 3391869) (lf 80273610948740) (lf 80273610948740)) (node (lf 1053937981860438154) (lf 81370235961352) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 134704470319301) (lf 1099000919389798492) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 8117504222524730900500) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 26939175837705) (lf 1277980) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053122240658) (lf 122605478903828) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332555767837) (lf 103358119936008) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 114356457701412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 8855220876281263800364) (lf 12550643867) (lf 12550643867)) (node (lf 3825606689) (lf 882796792805621798) (lf 3825606689) (lf 3825606689)) (node (lf 7315693605) (lf 91262015537164) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 103361341259824) (lf 3326211) (lf 3326211))) (node (node (lf 1315075283132653572) (lf 2031736) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8191291231262545068174) (lf 936856481008582724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 81367081975828) (lf 7584211047) (lf 7584211047)) (node (lf 3162443) (lf 9002947960054632546364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 7600815242275805528080) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 108864469516296) (lf 59927477755949) (lf 59927477755949)) (node (lf 12618104422856248672326) (lf 111055640559624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 882796790993436708) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 8265123215508996046876) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1004411578487455764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 101162317971464) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056863) (lf 1044926379994775590) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 116559775957036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 1044940128319766570) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 891806189405683724) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 1098987168514752560) (lf 3326229) (lf 3326229))) (node (node (lf 100617059360903) (lf 136351656640566) (lf 100617059360903) (lf 100617059360903)) (node (lf 132506252353743) (lf 1004413780866187334) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 9002758786880050085908) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 9003002007648207601732) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2885787659) (lf 8855220860888101011472) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 127558314950664) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950549) (lf 936830091722391560) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 111055640854564) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243039678052057092) (lf 7822203205952626606120) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11585104750433446215706) (lf 1098959680724262932) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 108858899480584) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 990885382684278826) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 9150666019036560490540) (lf 221199) (lf 221199)) (node (lf 7047094341) (lf 115455096930352) (lf 7047094341) (lf 7047094341)) (node (lf 136904835915945) (lf 882806686598234124) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244331) (lf 1098999263142838320) (lf 3244331) (lf 3244331))) (node (node (lf 57728185999399) (lf 131955623329876) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026183699) (lf 1099000917913403462) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 7231952420594004721684) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 8117513259410799607882) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 122607894986764) (lf 3288703017) (lf 3288703017)) (node (lf 138003542139035) (lf 120952453365768) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 891820483057057828) (lf 16980599019) (lf 16980599019))) (node (node (lf 1761431) (lf 123156577386536) (lf 1761431) (lf 1761431)) (node (lf 4094009373) (lf 111057050353700) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 127550597431304) (lf 942187) (lf 942187)) (node (lf 1056865) (lf 846777889042399280) (lf 1056865) (lf 1056865))) (node (node (lf 1826967) (lf 9150512897748741242926) (lf 1826967) (lf 1826967)) (node (lf 128656686538890) (lf 1044957721042681906) (lf 128656686538890) (lf 128656686538890)) (node (lf 7181262891) (lf 1098989367538040844) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 7674728341350577111096) (lf 3350935) (lf 3350935))) (node (node (lf 15570641062) (lf 8265105228598277226574) (lf 15570641062) (lf 15570641062)) (node (lf 64327672045651) (lf 1044957723055947856) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 8560172037099036901396) (lf 2007157) (lf 2007157)) (node (lf 3441009) (lf 8560280157574954451026) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 1098993765584830546) (lf 155653)) (node (lf 32438747504683) (lf 9298140914424935563348) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 1044950575089516626) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 8117459186528457113620) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (node (lf 62125695639569) (lf 108858027065356) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675162) (lf 828753594659684360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1098986069003108388) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237141) (lf 8265069178910537269288) (lf 1237141) (lf 1237141)) (node (lf 139100906021021) (lf 120952655151140) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 801722100888010764) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 945857082320945200) (lf 17249018081) (lf 17249018081))) (node (node (lf 270365) (lf 117659958689846) (lf 270365) (lf 270365)) (node (lf 100949364644900102929432590) (lf 891817741928415288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1098992666072973324) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 9002893914660080746552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 105014500835336) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 1099005860212703327) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 8560235087493820203028) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849072136) (lf 138548935098396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 105013292957716) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492372788973043740) (lf 115454224236552) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 1098993765584617508) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 113261241024556) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253261226016) (lf 1044940128051331110) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 15638241477) (lf 107756703219724) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 945863679390810160) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 1004423676336767044) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 909808493555646484) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 7674737355146901635140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 6420241635954756255760) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 122609103093768) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134423) (lf 7247855624) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 93461709930532) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 1004417076045676564) (lf 8120639543) (lf 8120639543)) (node (lf 1135028616763703452) (lf 891820483057057800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 909407) (lf 8560172046994641551398) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 136350985551916) (lf 121506840682645) (lf 121506840682645)) (node (lf 126458200178887) (lf 105015977410608) (lf 126458200178887) (lf 126458200178887)) (node (lf 15503777959) (lf 101158828245004) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 945870276460675120) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981128999046) (lf 138550948364346) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123159329751184) (lf 990900782491205702) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129454063665) (lf 882786895388868628) (lf 62129454063665) (lf 62129454063665)) (node (lf 3490135) (lf 7748569368537659473990) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476885643) (lf 116557896908816) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 134148203995144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 1098959680723648520) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 7248150564) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312389) (lf 116559507521576) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 12818186276) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305041) (lf 945870276460675080) (lf 15101305041) (lf 15101305041)) (node (lf 9445859000902036996286) (lf 9002920928561263624234) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 113261375242286) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 127556167467056) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 990895278289027084) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244337) (lf 9002893911361545863218) (lf 3244337) (lf 3244337))) (node (node (lf 31338833158153) (lf 131955757547606) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668972421138) (lf 1004423676739420234) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7718199347) (lf 9002839851673342902292) (lf 7718199347) (lf 7718199347)) (node (lf 3228003) (lf 990902975944425546) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1161938600137375748) (lf 3375481) (lf 1099005860212736104) (lf 1161938600137375748)) (node (lf 96218878664843) (lf 107764958093380) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832804051) (lf 122609640243282) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 7674755343157132083220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 94568469331996) (lf 11745222795) (lf 11745222795)) (node (lf 1378164161762451474) (lf 120952655151116) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 53332555817045) (lf 1044926379994693640) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 945866977925742628) (lf 2072701) (lf 2072701))) (node (node (lf 1515681) (lf 8855392010868080934952) (lf 1515681) (lf 1515681)) (node (lf 138551150198940) (lf 127558314950692) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 909808493555515404) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1098979471933243440) (lf 3187075) (lf 3187075))) (node (node (lf 794657) (lf 138550948364346) (lf 794657) (lf 794657)) (node (lf 131405666967751) (lf 1044957721713770556) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 1098993765584617484) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 9002902921859335503928) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 105015306240008) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330671253) (lf 2416017416) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 990873289130475540) (lf 16712130803) (lf 16712130803))) (node (node (lf 114359947894926) (lf 123155772080156) (lf 114359947894926) (lf 114359947894926)) (node (lf 101717107957927) (lf 1004400583371014164) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 134148203610120) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 127550597431332) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (node (lf 15302557893) (lf 105014769352746) (lf 15302557893) (lf 15302557893)) (node (lf 7986815079) (lf 115454224138252) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 1098986069003108400) (lf 3457297) (lf 3457297))) (node (node (lf 10847144912192706764806) (lf 123159932829786) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412305) (lf 107764958199876) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 1044916484390027284) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 891820485607211076) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 7822194185559232315408) (lf 13356032135) (lf 13356032135)) (node (lf 12617883818) (lf 115455096930312) (lf 12617883818) (lf 12617883818)) (node (lf 9076798001593970114710) (lf 81367081844744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 1044928579017981988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 8264916056523206393896) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1004423673115541524) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 1044942872669356040) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 990883184735125542) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084564) (lf 8855392013067104190508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575865442438) (lf 108864469516336) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584161895) (lf 114354578391052) (lf 7584161895) (lf 7584161895)) (node (lf 3227941) (lf 1098992666072973360) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 123159127523406) (lf 31338833174565) (lf 31338833174565)) (node (lf 131956429430928) (lf 1044943972181205062) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419314385) (lf 945837291111579668) (lf 141303419314385) (lf 141303419314385)) (node (lf 3244381) (lf 8560280150977884684358) (lf 3244381) (lf 3244381)))) (node (node (node (lf 24740957921293) (lf 131951059927056) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 12818087948) (lf 3288719405) (lf 3288719405)) (node (lf 104576584825608357357961242) (lf 97859890610184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 891813885987192868) (lf 16712016057) (lf 16712016057))) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 107764957872164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 990907372917112840) (lf 15101206689) (lf 15101206689)) (node (lf 8658067553) (lf 1044928579286925354) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 131953073193006) (lf 1826977) (lf 1826977)) (node (lf 1486246156383641610) (lf 134153237332016) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1117024664621449384) (lf 1044942872669356044) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424567) (lf 9003056040948131495986) (lf 3424567) (lf 3424567))) (node (node (lf 57728186064937) (lf 138553095848026) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089990970954121427) (lf 122609103372362) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662515) (lf 7674692292762348781588) (lf 16443662515) (lf 16443662515)) (node (lf 3178861) (lf 8117513262709334491216) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 6375440392) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785989) (lf 1044957723861254236) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 909808495837659156) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 9297933718055750565916) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 134148203995148) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398294557) (lf 93465736462344) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 945870276460675108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 95669054717996) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 860285396503117862) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1044916484389896204) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 945859281344233520) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 1785946) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 909834889686761540) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 127550597431308) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 9003002001051137835064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13154549893) (lf 6420223621556246741008) (lf 13154549893) (lf 13154549893)) (node (lf 26941055082509) (lf 107764957872136) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 101158827950088) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1098959680724369428) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 8043735265026314502172) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1004410478975811604) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 909828284765110280) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054572732) (lf 882796790993518630) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569869) (lf 102266124582956) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 909832139498405930) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 134148203511820) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 990900775847247920) (lf 3227925) (lf 3227925))) (node (node (lf 100616656707719) (lf 117659958689846) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965201) (lf 1099000917779185732) (lf 7583965201) (lf 7583965201)) (node (lf 16040714415) (lf 7231871355800711905300) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 8560235113882099269700) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740061023700435124228) (lf 95667175669776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189349415) (lf 122610311200776) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950551) (lf 882786895388639240) (lf 16711950551) (lf 16711950551)) (node (lf 16712130805) (lf 103358119936036) (lf 16712130805) (lf 16712130805))) (node (node (lf 1243008891726479364) (lf 95668786282536) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33539064487979) (lf 105013293449236) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 945864778902454280) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 882798990016774186) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853224596) (lf 9298140892434703007788) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 7047094343) (lf 114362027737136) (lf 7047094343) (lf 7047094343)) (node (lf 108807751488355205487820840) (lf 7248150540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 1098993765584617520) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663433) (lf 117661971955796) (lf 26940786663433) (lf 26940786663433)) (node (lf 63228026200147) (lf 122608834936902) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541456) (lf 1098959680723877908) (lf 140753663541456) (lf 140753663541456)) (node (lf 3318163) (lf 1098987168515063878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887652997286160605194) (lf 102264245534736) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719377) (lf 6375735308) (lf 3288719377) (lf 3288719377)) (node (lf 121510733439131) (lf 111055640756232) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 945859281344233508) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 113260972589096) (lf 1237139) (lf 1237139)) (node (lf 4094124061) (lf 108858027065380) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 1044956066809085960) (lf 942181) (lf 942181)) (node (lf 1056889) (lf 1044932977064558640) (lf 1056889) (lf 1056889))) (node (node (lf 1826971) (lf 123156980039726) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 909832140035276850) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 1098987168514752524) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 7748479288848530505784) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160359) (lf 136355548954736) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970954113170) (lf 990906273606893648) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315699) (lf 7305793440084505690132) (lf 16846315699) (lf 16846315699)) (node (lf 3342701) (lf 9003002014245277368400) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1053944578930204810) (lf 122605478772744) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 117112149942421) (lf 127556167499880) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 8560226080294565445652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361882121) (lf 113260167282716) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390676114) (lf 860278798225293332) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725987057693) (lf 107756703318024) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 1098992666072973348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 9297942734051098345516) (lf 14698127515) (lf 14698127515)) (node (lf 1441184869865881632) (lf 1004410480183771174) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7852564549) (lf 93461307228172) (lf 7852564549) (lf 7852564549)) (node (lf 3408135) (lf 1098981670956531760) (lf 3408135) (lf 3408135))) (node (node (lf 1315106069726691365) (lf 2064508) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 8781650092566125297806) (lf 1004417079266902084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 801722100888141844) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 945859283089244220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 7822176171160722800656) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 108858027065352) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248672278) (lf 114354578096136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 936839987327189028) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 9298140883638609985564) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 909832138022010900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 1098979471933243400) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007727) (lf 9002812839971183280166) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186389) (lf 117659287601196) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687883271) (lf 1044957720505810986) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 936842186350477324) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 936859778536783920) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 9150539923744552026166) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085573265) (lf 936857580520210502) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084186217) (lf 6936741465019331723284) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359063) (lf 1044942872938086468) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033271307) (lf 100065222246416) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 12818677768) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843413) (lf 945837291111350280) (lf 1843413) (lf 1843413)) (node (lf 141303956283625) (lf 114354578391076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046450943836164) (lf 8264925063722461151272) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 1099000914557960212) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695248) (lf 1098987168514752520) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023647) (lf 1044928579018031146) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 9298276000423524368428) (lf 778267) (lf 778267)) (node (lf 5436383241) (lf 122609640030256) (lf 5436383241) (lf 5436383241)) (node (lf 136905372803301) (lf 891813885987192844) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 127550597431344) (lf 3309867) (lf 3309867))) (node (node (lf 57727112241161) (lf 136353669906516) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668972429395) (lf 936859779543466058) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679251) (lf 7453313349478921994260) (lf 7852679251) (lf 7852679251)) (node (lf 3473761) (lf 8560235117180634153034) (lf 3473761) (lf 3473761)))) (node (node (node (lf 3154255887) (lf 119856431841296) (lf 3154255887) (lf 3154255887)) (node (lf 3288702993) (lf 107764957872140) (lf 3288702993) (lf 3288702993)) (node (lf 120410684874907) (lf 127550328438792) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 945863679390810148) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 131952670539816) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 122609103093796) (lf 8389107757) (lf 8389107757)) (node (lf 1594336947366314084) (lf 1099005860212703240) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17249050873) (lf 882806686598234160) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 8855392014166615818286) (lf 1564815) (lf 1564815)) (node (lf 128657491845258) (lf 122607492759602) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943819) (lf 945870276460675084) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 7748515317645549535288) (lf 3375425) (lf 3375425))) (node (node (lf 127555698237606) (lf 8043744303011894837332) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995624981) (lf 114356457824336) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 9002893894868871446548) (lf 68727597867093) (lf 68727597867093)) (node (lf 3457393) (lf 990907373990936658) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 1044956067077619804) (lf 90119)) (node (lf 10994736874783114616842) (lf 9298167936022699835476) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51132995510293) (lf 1044950569250971730) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 8560181044298291658772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956871) (lf 7822347307946563190800) (lf 9731956871) (lf 9731956871)) (node (lf 7583703057) (lf 111063492804620) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029609626) (lf 882796790993436680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 1044943972181000228) (lf 16846250171) (lf 16846250171))) (node (node (lf 1515671) (lf 8855364989270316662824) (lf 1515671) (lf 1515671)) (node (lf 139100905906333) (lf 122610311200804) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 846758097832804364) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 990893079265738800) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 123157516910646) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 1004411580903374904) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764498567338) (lf 990907372917112844) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522881) (lf 7674737348549831868472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 105014769303560) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416773) (lf 1099005867393450088) (lf 16443416773) (lf 16443416773)) (node (lf 7986798679) (lf 945837292856688660) (lf 7986798679) (lf 7986798679))) (node (node (lf 10738606222) (lf 116558702215196) (lf 10738606222) (lf 10738606222)) (node (lf 65424767508531) (lf 81370236190740) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492374438441811996) (lf 120952453464072) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719037) (lf 1044956066809085988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 116559775957036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 105014501408806) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 108856349065228) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 990899676335603760) (lf 3260685) (lf 3260685))) (node (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 1044942878508122180) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 936830091722522644) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 7748524331441874059332) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 12617883818) (lf 114355585286152) (lf 12617883818) (lf 12617883818)) (node (lf 16577650887) (lf 134148203315208) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 891806189405683748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 7600833269868454576168) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 945837291984273428) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471708) (lf 936856480001851400) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14093889000144529899614) (lf 9002893904764476096550) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121508719763613) (lf 138550008840236) (lf 121508719763613) (lf 121508719763613)) (node (lf 117661570228358) (lf 122608163455024) (lf 117661570228358) (lf 117661570228358)) (node (lf 9076870068535266164902) (lf 103358119936012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 990906273405468720) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531652230) (lf 116562057658446) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773392) (lf 990900776048754758) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991998988336) (lf 891794094777827348) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3391835) (lf 8560226107782356140102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 134155384815624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 91262015537160) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 134148203610148) (lf 17249018089) (lf 17249018089))) (node (node (lf 14295474325) (lf 117659019165736) (lf 14295474325) (lf 14295474325)) (node (lf 138001260109995) (lf 14965669924) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 990906273405468680) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 936842188229836842) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 116559910174766) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 127558314950704) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 103361341259788) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162419) (lf 9002902918560800620594) (lf 3162419) (lf 3162419))) (node (node (lf 57728185999397) (lf 136353804124246) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953392339) (lf 1044946171204460618) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 7231970434992514236436) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 9003002010946742485066) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 115461539487826) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916741) (lf 1098993765584724050) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 7748542319452104507412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 94568469331996) (lf 13892706443) (lf 13892706443)) (node (lf 1378164162030886930) (lf 122610311200780) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725987057755) (lf 91266713174024) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084829) (lf 990902974870536228) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 101165808402580) (lf 9150539916047970631720) (lf 101165808402580) (lf 101165808402580)) (node (lf 1135011022429847708) (lf 14966161444) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315726437) (lf 936830091722391564) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 882808885621522480) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 1687630) (lf 1319069) (lf 1319069)) (node (lf 114912858267791) (lf 891820491177246788) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 1044956066809085964) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 8560226100085774745656) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 105015708942344) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206549) (lf 91262015340552) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 9003001981259928535060) (lf 16712130791) (lf 16712130791))) (node (node (lf 114359947894926) (lf 136349911810076) (lf 114359947894926) (lf 114359947894926)) (node (lf 135802102669491) (lf 1004403881905946644) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766869) (lf 1098976173398310920) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606975676) (lf 1099005860212703268) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537050976269) (lf 138550008840236) (lf 33537050976269) (lf 33537050976269)) (node (lf 14228693124) (lf 122606955397162) (lf 14228693124) (lf 14228693124)) (node (lf 7047274567) (lf 120952453365772) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 909835981346619440) (lf 3490065) (lf 3490065))) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 107759388057668) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 81371108507668) (lf 16040943791) (lf 16040943791)) (node (lf 3293521) (lf 9002902928456405270596) (lf 3293521) (lf 3293521)))) (node (node (node (lf 891803995751956615) (lf 8264916043329066860560) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12617883818) (lf 122609640030216) (lf 12617883818) (lf 12617883818)) (node (lf 15101255893) (lf 801722100888010760) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259417144) (lf 93465736462372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 8855211866882985787432) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 1044940126843371540) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 107759387836424) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1044926380263669798) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939732) (lf 8855401020266358947884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436399685) (lf 122608834625584) (lf 5436399685) (lf 5436399685)) (node (lf 8121098345) (lf 115454224236556) (lf 8121098345) (lf 8121098345)) (node (lf 3260709) (lf 990907372917112880) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 131955220676686) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1044957722384859206) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 990873288056373268) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3277149) (lf 9003002008747719229510) (lf 3277149) (lf 3277149)))) (node (node (node (lf 80999653353768227677749252) (lf 138548129792016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719401) (lf 14965571596) (lf 3288719401) (lf 3288719401)) (node (lf 104576584825608357357895706) (lf 101158828146696) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 936849882931986468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838659603) (lf 100066832859176) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 107758515421220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 1044950569250865160) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056893) (lf 882803388063301680) (lf 1056893) (lf 1056893))) (node (node (lf 1269911) (lf 138550143057966) (lf 1269911) (lf 1269911)) (node (lf 1486246157188947978) (lf 134148203995184) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1925227) (lf 107759387836428) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 1098976173398786098) (lf 3506487) (lf 3506487))) (node (node (lf 57727649128457) (lf 131956428636256) (lf 57727649128457) (lf 57727649128457)) (node (lf 981902380739747986) (lf 1099000918181838922) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880275) (lf 8117414150532183326740) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 8560235120479169036368) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 837765199746654346) (lf 14965374984) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 134705007206611) (lf 120953527591004) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863588) (lf 9002920916466635718676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 95667980976156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102266796662930) (lf 134155384815628) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718605853) (lf 97859890708488) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 990906273405468708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 95669054717996) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 860288695038050342) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 81371108376588) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 990895278289027120) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 1835104) (lf 1843361) (lf 1843361)) (node (lf 131405532717199) (lf 909834883244310596) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314358828) (lf 1099005860212703244) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293511) (lf 9002893916859104002108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 107758515421192) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426781003847) (lf 107756703023112) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 91262686642212) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 8265096193911231774748) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 891817739512496148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 936849882931986440) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609204125884) (lf 936839987327270950) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127537679366701088780) (lf 9297996777246626889772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5839118407) (lf 945849386612178986) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 1044926379994693644) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 1044943972181000240) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 909835989198389318) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 7748380189865518874644) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 9002956971651933814852) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 11142328842871013457934) (lf 127556167467016) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1843415) (lf 891794094777597960) (lf 1843415) (lf 1843415)) (node (lf 16712130793) (lf 107756703318052) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182981046450943836164) (lf 95668786282536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 81371108990996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 990900775847247880) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 891806189405732906) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 8855446056262632734764) (lf 270359) (lf 270359)) (node (lf 5436399625) (lf 114355585286192) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803303) (lf 134148203610124) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 1044956066809086000) (lf 3424553) (lf 3424553))) (node (node (lf 57727649128487) (lf 119860995244116) (lf 57727649128487) (lf 57727649128487)) (node (lf 63228026216531) (lf 1098987173548294214) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731804368) (lf 801722104780570644) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3375457) (lf 7748569370736682729546) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9887652997285959254020) (lf 113259361976336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583703087) (lf 105015306240012) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139083) (lf 114354578292744) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 990895278289027108) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (node (lf 8389107771) (lf 122608834625572) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 120953527566344) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 97863783039024) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 131953073193006) (lf 1237135) (lf 1237135)) (node (lf 128657491869899) (lf 1004418177570586674) (lf 128657491869899) (lf 128657491869899)) (node (lf 7315742763) (lf 945866977925742604) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 8117414170323392626744) (lf 3391803) (lf 3391803))) (node (node (lf 12349415590) (lf 138555109113976) (lf 12349415590) (lf 12349415590)) (node (lf 1744981) (lf 1004423677142073424) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 7748515297854340235284) (lf 16309182643) (lf 16309182643)) (node (lf 3285391) (lf 9003056057440805912656) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 1053944579064422538) (lf 12818087944) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470319253) (lf 127550597431391) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 936830093601931284) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 44533509398541) (lf 116558702215196) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376620322962) (lf 1004393986301149204) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718556701) (lf 108856349163528) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 990907372917112868) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 100067101294636) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253529727024) (lf 1004413778718703654) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7852564517) (lf 3221520396) (lf 7852564517) (lf 7852564517)) (node (lf 3457287) (lf 891820483057057840) (lf 3457287) (lf 3457287))) (node (node (lf 10773348923201055662084) (lf 116562057658446) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8781650092566125265038) (lf 945863680263340100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 846758097832935444) (lf 7584210991) (lf 7584210991)) (node (lf 3260747) (lf 9002956967253887303740) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764917767) (lf 8264898028930557345808) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 122608834625544) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248573974) (lf 115454223941640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 990883183660941348) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 9298167905236374257692) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 909808494965243924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 945859281344233480) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007711) (lf 7674674288259443916838) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 119858310889516) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511622) (lf 122606955888682) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911015) (lf 93465736462348) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 945866977925742640) (lf 3473693) (lf 3473693))) (node (node (lf 819750800968704134) (lf 116560715481146) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132505178595473) (lf 945864786217418822) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 765693307761541140) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408215) (lf 9003056050843736145988) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 102264245534736) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 7248535560) (lf 131403384971407) (lf 131403384971407)) (node (lf 2040021) (lf 990873288056143880) (lf 2040021) (lf 2040021)) (node (lf 17249018101) (lf 115454224236580) (lf 17249018101) (lf 17249018101))) (node (node (lf 1243039678521843716) (lf 8855220874082240544808) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 138001394393267) (lf 105014500835364) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 945866977925742600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 93465736511530) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 100067235512366) (lf 188431) (lf 188431)) (node (lf 7046995977) (lf 120959097602096) (lf 7046995977) (lf 7046995977)) (node (lf 132506789388457) (lf 936849882931986444) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 1099005860212703280) (lf 3359023) (lf 3359023))) (node (node (lf 31339370061861) (lf 138552693194836) (lf 31339370061861) (lf 31339370061861)) (node (lf 12470404365078758055954) (lf 945866978798223434) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7852679219) (lf 7748461254658811691028) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 945866979670638666) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5301739535) (lf 123154966773776) (lf 5301739535) (lf 5301739535)) (node (lf 7583703085) (lf 107758515421196) (lf 7583703085) (lf 7583703085)) (node (lf 138003407790235) (lf 7248052232) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 990899676335603748) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 136350717116456) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 114355585286180) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 134148204101640) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 891813885987192880) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 9150548926545760272430) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212746) (lf 1098983324385181746) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943787) (lf 990906273405468684) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 8117450199120411656248) (lf 3408193) (lf 3408193))) (node (node (lf 127555698237606) (lf 8265105231896812109908) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158341) (lf 122609506025552) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 7453376399873705295892) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3482023) (lf 9003002015344788996178) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 9003056064037875679324) (lf 155655)) (node (lf 10994736881380184383498) (lf 9298167939321234718810) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 64327672045589) (lf 1044957723190165586) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 891794097328144404) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745239183) (lf 8855391997673941401616) (lf 11745239183) (lf 11745239183)) (node (lf 91882494582086001678942224) (lf 114355585286156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224371956382669815962) (lf 936839987327189000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 108858899480612) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319061) (lf 7896161319033439420456) (lf 1319061) (lf 1319061)) (node (lf 103916332482716) (lf 127556167467044) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990891) (lf 882786895388639244) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 1044936275599491120) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 270353) (lf 1523770) (lf 270353) (lf 270353)) (node (lf 131405666967755) (lf 1044957721445335096) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930667) (lf 1044950569250865164) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 12818186248) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295802005) (lf 134155384815724) (lf 14295802005) (lf 14295802005)) (node (lf 7986798647) (lf 9002956945263654748180) (lf 7986798647) (lf 7986798647))) (node (node (lf 114359947894926) (lf 117658213859356) (lf 114359947894926) (lf 114359947894926)) (node (lf 11437512781245968695318) (lf 122605479002132) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890978005) (lf 127550328537096) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224522429) (lf 120953527566372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 119858310889516) (lf 1286173) (lf 1286173)) (node (lf 1459221260487139332) (lf 122606687453222) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1892455) (lf 111055640756236) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1044942872669356080) (lf 3293453) (lf 3293453))) (node (node (lf 56628003266567) (lf 131955623329876) (lf 56628003266567) (lf 56628003266567)) (node (lf 5436465169) (lf 1044942872669577284) (lf 5436465169) (lf 5436465169)) (node (lf 16175194319) (lf 945837291111481364) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 8117459212916736180292) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 94567664025616) (lf 11208417415) (lf 11208417415)) (node (lf 12617883818) (lf 122609505796104) (lf 12617883818) (lf 12617883818)) (node (lf 14430036119) (lf 81366276538376) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 936842186350477348) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161207443) (lf 7822194198753371848744) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262908968) (lf 1004418175557320724) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1826911) (lf 945863679390810120) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 9002956955159259398182) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 8265069181109560524844) (lf 121508719730837) (lf 121508719730837)) (node (lf 126457663250566) (lf 107764957872176) (lf 126457663250566) (lf 126457663250566)) (node (lf 1908841) (lf 107756703318028) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1044949469739221040) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 117661569302606) (lf 1384489) (lf 1384489)) (node (lf 1080987069898670224) (lf 1004423676470984774) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991730552880) (lf 909808493555744788) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490139) (lf 8117513257211776352326) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 105013292728332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 93461307228168) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 1098976173398310948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295408773) (lf 123156577386536) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109979) (lf 122607492284452) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 1044949469739221000) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 945849387484594218) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 117659421818926) (lf 1319055) (lf 1319055)) (node (lf 1486246157188972619) (lf 12818677808) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117020816129425576) (lf 1098981670956531724) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227955) (lf 9002920932959310135346) (lf 3227955) (lf 3227955))) (node (node (lf 57727112224777) (lf 138552827412566) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361361107) (lf 1044957722653294666) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 7305757411287486660628) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 9003056054142271029322) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 127556167467103) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443416787) (lf 1044956072647655516) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 8117477200926966628372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222791) (lf 8043555121041219354652) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 127556167467020) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 93461709930504) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558109) (lf 111057922768932) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 9298113868637915480104) (lf 1269787) (lf 1269787)) (node (lf 138551150084252) (lf 134155384815652) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852597349) (lf 945837291111350284) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 891816085010481200) (lf 3227907) (lf 3227907))) (node (node (lf 10805813393) (lf 1736788) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967695) (lf 891820484734795844) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144620) (lf 120953527566348) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 8117513249515194957880) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 8264843985735028801552) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 122607894986760) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 93461307031560) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 1044916484659019796) (lf 16712130775) (lf 16712130775))) (node (node (lf 13959954577) (lf 138548935098396) (lf 13959954577) (lf 13959954577)) (node (lf 101717107859607) (lf 1004406080929234964) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 882806686598234120) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 134148204101668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 100067101294636) (lf 51129237020685) (lf 51129237020685)) (node (lf 15302434948) (lf 882810541734133802) (lf 15302434948) (lf 15302434948)) (node (lf 7047274535) (lf 127550328438796) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 936857579513495600) (lf 3522833) (lf 3522833))) (node (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096337) (lf 122608700719172) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 1098959680723779604) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 8560226106682844512324) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1140924423) (lf 8855211853688846254096) (lf 1140924423) (lf 1140924423)) (node (lf 1540269) (lf 120959097602056) (lf 1540269) (lf 1540269)) (node (lf 16711868629) (lf 828743699054886920) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710125199416) (lf 97859890708516) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7748434236364146507923) (lf 9150359772062875484200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 1044916484390510612) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 1098986069003108360) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 828755793683021866) (lf 2105535) (lf 2105535))) (node (node (lf 990895282853224602) (lf 8265123224305089069100) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7047012421) (lf 111063492804656) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 120952453464076) (lf 7584161833) (lf 7584161833)) (node (lf 3309861) (lf 1044950569250865200) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 136353267253326) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 108864469827654) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 1044916484390125588) (lf 140753663541480) (lf 140753663541480)) (node (lf 3293533) (lf 1044943972449714246) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9887580933094851559428) (lf 100065222246416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 105014769303564) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439179) (lf 107756703219720) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 1044936275599491108) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 7822239234749645635624) (lf 5838659591) (lf 5838659591)) (node (lf 1548349) (lf 122608700391460) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 115455969345544) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 936846584397054000) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 9150404811357684154414) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694858) (lf 134155384815664) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449976939) (lf 1044943972181000204) (lf 7449976939) (lf 7449976939)) (node (lf 3211577) (lf 7231970454783723536440) (lf 3211577) (lf 3211577))) (node (node (lf 57728185999369) (lf 136354475212896) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771796639890) (lf 945870277333106768) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880243) (lf 8560136008302017871892) (lf 16577880243) (lf 16577880243)) (node (lf 3260781) (lf 945870278205522000) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1053944579064430763) (lf 105013292728328) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121510330785941) (lf 122610311331932) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863572) (lf 7748569341049868779540) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (node (lf 133053390700723) (lf 81370236092436) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057749) (lf 101158828245000) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 1044949469739221028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 8264925065921484406828) (lf 10537361547) (lf 10537361547)) (node (lf 4094107697) (lf 882810541465698342) (lf 4094107697) (lf 4094107697)) (node (lf 7315693637) (lf 1098959680723648524) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1044938474622779440) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 1966192) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125297862) (lf 1004413780731969604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 134148204101644) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 9002902924058358759484) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 122608700391432) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834326425623) (lf 108856348868616) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 828753594659684388) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 9298113862040845713436) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 891794096455729172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1044936275599491080) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 990883183661023270) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 113261241024556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839052807) (lf 1004423674591936554) (lf 5839052807) (lf 5839052807)) (node (lf 15638257863) (lf 93461709930508) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 108858899480624) (lf 3293461) (lf 3293461))) (node (node (lf 127004935774343) (lf 131953610063926) (lf 127004935774343) (lf 127004935774343)) (node (lf 12396716473473078771728) (lf 909835982755938374) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 747678909252026388) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 8560280149878373056580) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1006739467) (lf 7822203192758487072784) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842871013425166) (lf 127550328922120) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 2040023) (lf 909808493555515400) (lf 2040023) (lf 2040023)) (node (lf 136905775456441) (lf 108856349163556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243039678521843730) (lf 7600842277067709333544) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11585104750433446281242) (lf 122605479493652) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827023) (lf 1044943972181000200) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 936842186350526506) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 9298167914032467279916) (lf 778273) (lf 778273)) (node (lf 7047012361) (lf 115461539381296) (lf 7047012361) (lf 7047012361)) (node (lf 132506789404841) (lf 1098976173398310924) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 120953527566384) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174537) (lf 123159530176596) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 1098987168514957382) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663492304) (lf 9002812830075578630164) (lf 140753663492304) (lf 140753663492304)) (node (lf 3408225) (lf 9002947967751213940810) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9887652997286160605188) (lf 116557896908816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 62125695688721) (lf 105015708942348) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733373595) (lf 115454224138248) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 103361341259812) (lf 16980599027) (lf 16980599027))) (node (node (lf 1499287) (lf 119858042454056) (lf 1499287) (lf 1499287)) (node (lf 68723570860061) (lf 111063492804644) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1098999263142838280) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 1098976173398310960) (lf 1056881) (lf 1056881))) (node (node (lf 1564823) (lf 138550143057966) (lf 1564823) (lf 1564823)) (node (lf 119860593516682) (lf 1004423675128807474) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449960523) (lf 1044946171204288524) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 7305793459875714990136) (lf 3506491) (lf 3506491))) (node (node (lf 127555698237606) (lf 8855392031758801862734) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995625029) (lf 1044949469739343952) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 8117450179329202356244) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375473) (lf 1098992666073202768) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 6375637000) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 127558314983528) (lf 14832804037) (lf 14832804037)) (node (lf 8121147495) (lf 9002947938064399990804) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398537) (lf 117658213859356) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 765693306889125908) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 111055640854536) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 1044950569250865188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 102266124582956) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253529727008) (lf 945860936248999974) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 6778560549) (lf 101158828146700) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 909834881834975280) (lf 3293449) (lf 3293449))) (node (node (lf 1315106069458231300) (lf 117661569302606) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8781650092016033906830) (lf 1004418178778546244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 882786895388770324) (lf 7449927727) (lf 7449927727)) (node (lf 3293515) (lf 990895279363031100) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 8855193839290336739344) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 111063492804616) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134471) (lf 120952453169160) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 1044926379994693668) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 6420241649148895789096) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1004413777510744084) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 990895278289027080) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974959) (lf 8560118003799113007142) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 123156845821996) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 105015306240048) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1098971775351734284) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 990902974870536240) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981531660455) (lf 117660227125306) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132506252353681) (lf 945864779774967878) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 828743699055116308) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424599) (lf 1098986069003436100) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476787339) (lf 1179664) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 14966161416) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040033) (lf 1044916484389896200) (lf 2040033) (lf 2040033)) (node (lf 16712114409) (lf 120952453464100) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312403) (lf 100066832859176) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 93464864047140) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 111057922768904) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 9002812842170206535722) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 102266258800686) (lf 778255) (lf 778255)) (node (lf 7047094281) (lf 120952655151152) (lf 7047094281) (lf 7047094281)) (node (lf 136904835899561) (lf 101162317971468) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408175) (lf 134148204101680) (lf 3408175) (lf 3408175))) (node (node (lf 26940786647049) (lf 119861129461846) (lf 26940786647049) (lf 26940786647049)) (node (lf 12470512451469814947858) (lf 1004418179181199434) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986896979) (lf 8117396136133673811988) (lf 7986896979) (lf 7986896979)) (node (lf 3514795) (lf 9002956974950468698186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 3154239495) (lf 131951059927056) (lf 3154239495) (lf 3154239495)) (node (lf 3288670225) (lf 122608700391436) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029675210) (lf 134148203511816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1044942872669356068) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 138549740404776) (lf 14429905047) (lf 14429905047)) (node (lf 103916399599773) (lf 115455096930340) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 81366276538380) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 909828284765110320) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140627507527822) (lf 1490998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 882810542673657912) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 1044949469739221004) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 8560172056890246201400) (lf 3440961) (lf 3440961))) (node (node (lf 15570763945) (lf 8265123246295321624660) (lf 15570763945) (lf 15570763945)) (node (lf 46734814781461) (lf 990907373118521426) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 7674737328758622568468) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506545) (lf 1044950569519480914) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p27529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b123f0c81f0d8913ee3f184fa8e8b1f8427d47438fce13ea38ec7e509f505863a281608e371d0c0b040418e36010238cc71d0081002e38c800a8e2b1c5400547118e22002a387c70f00151c26384800a8873133421c443b899a10ea21ec4cd08790e0e2678382a257132426e44db8992136a760c18b1d8141462699050a1db0c4487650ad8a8642b284dc6f9213542c62fa90b0a0f3146483c509f89a6427a829c31520a540c62919030a05712c4815503f806240fa131c31504c509a618a8268873f135c1cf447f89a611fa1ccc4d707310e5e26b8396873b135c1ce42b786260ada15dc31305750af618982bc85db0c44176502580be4092225c4d508950ad618982b485730c4c15c448789a6121a241c4d3090512062698480890b134c24244ed89a213b288ac2cb222941ae189906aa06b00c481a51298a421852893c0c301d1449628286148eab203c3aa51238eda1f0e3ef87c28ed7203c3b551218b52173a88fc193015936e608c81489b6736cc6dc511d8e6e201a88dc043222e070288cc5410a7219b212fc6e304be05fa1a5c04b0a860d2a88bc08f0116006288ac3130c6203dc15c4ec189921be426e4db59b9a3c540968d4e9b6736cc6da84091d8136ce20083fd1b65444e18a808720a5440608881369f6310047d847418f0e1d02235c18b220105660898675079e11aa09ac1590269138626484e0a22313542688460a21f14e42b3510d8b4a168c284510b862603dc15a51098fb22036407880c9f7338b47dc83ff1ff9441636486d10d553b1e2fa91049d8b1bf43564db99b723b1c1ff8ec4a20f3cac6e983ff1ea5441606683eea2071bf484a90f50a11440626486f909ba427419050ff8b061422174c31105d143f60b1816d021943ee0b58179021943e606183f0a1ef134c26a83eaa1eb150429e86e2a1e7063408650f18472090c68e50ef81860fba876c67d05d1425637e90948e3f1f4c38f50eb81ee0aea874c537068d411629c81be8ebb41143ae50e780f6095a175c31105d54396188867d05d5438e08c814ea1c3160c033821aa1bf12dc1e54267862a099a86ec26321b716c42d68508a1b301641034757845e1d5a86bd0d7192e026c6a150d7813a027c61950d58052434e28b83268eaf145c2ba80590052081c3ab83268f1f1f4c3c750d1816a00ac200905d219f416406c47378fa61cda866c6a90842185a865c7910e731de439c50c999d633dc1fe8cc8a18f431c20383fb19e1431e675840119ed431628185050d11430e27f85010d1140a62a19028a183167413b807b04a942fe04d887ca17b14543498592a17714642ba805920f208148218746a1731d9439850b7a14a1bec371466789ae13541a546578cae199c3714765902a1d92057c93f0b1227c2054c0af02ce02a2053c089014d3efe85b851d0a323efa85bce810a2a3a0a85ac1df03a638e2859ce55039a3aca858c0cd07e542be0228093069542b615590288527006407d8293057142ae08d811706ed42a63bd90a790421d726d8cd99039a36c239dc81b0e75429633c86770a11428e446848f1279428672d8eb5039a32820acc15901410e6e26b80930735427e33f83e7090542763c187dd8fbe1f7284dc18b0645426633a811305ad425e1888685212b168c371509380620cba848c5f5019a0a620a9c5e50a1218b430c415182a2058c0a9508f8a26067a846c5a90ba5422e33e86e2a1131bf4355508789e242163f6874aa107079c0ce50818d22164a83fc01d013601c283ec4fd068d41ee34884070c0941e60138241034141de2b9858ea0eb15d4117858ea0e70b7c0bf50718b2641be3c587ed90121fb2834c6930c091d5e8348756a0db1fac2c747138e262014302506b8c7603fc15c47998f3241a640a8788a0cf16dc1e250658f3220543a35063801e0cba830c51b005a1024193505f880202d406d505d8a3a068282dc0db20b31d3439ac7f50e69196e3cc88150e411946328865b0dc5415e0978076a0ab169c2e950538b52099a828c67b0905413e82782350466310a827cc2b047631f2826c5630baf195433286e28b2b14e40f982af855e164602381c289e3165427885908ba3174436585d6a09715cc2c950498b06019c1bc40bd817e02f40bf439b8b660e6a132c31504c91ad626b85b3073d1ace35986c70d69411e26b839a8f2b1f4c3ca504590421fda3c9c8150f311c2e3858792a08720543ab50418aea08123f4c0f902fd1ed638987b48e1b1c343f4503f884e0cb281ec57306d540ee2c990398f3220543f550378b26163c37485c6a06b149481750338a460cba817c42f0661098618a82608f3f008c010801d003640bc1978d228e2f1c5c3cf5031884e0cc2817cd230a4634ba3a9c8150ea51d9e3b3875990121d62395c7db0ffa1caa07dc0fd01f60062816c0f501e60062815c67b0236120a814c04b0385187606082988c2f187428086169a6f34f469b82411db934f611a8233044234f2813cd1d1cc608bc721502584b20852811ceaf1cca08ec6995021848208d46aa501f818217ac14c501d822e046c1bd501b82ce05bc0a7501988060fdc7c850178a0a0a440e25013a02640561d783a51395404e4f683b110fd4046021804702fd403e8079011003a008467f5011a01e311c0138c28a01f007c012802b185508b61168239047e390a806c18b063d) (q (ReplayFast.packedGroup 6 0x2c4e0158b12854b148c0bb8169054946c60fa82a2a24710fc87750b3887e2c8e29b8348962b00ac28e8b13a19e067a588c7f50e990a8e18982a311be0c548f6895c91cb177430147bb86220c4c05880b3052a2c4a151c2a3057e2b748f7866b08ae2c8c51181e706ae239431480f123a6448c21e42a3a3de05dc36781690dba1eec336845d05462c5c29182a5866200c408642a3962a47bc3dd845d1622117c22b8b2915ba0c44189840907fa100c54d91b11626288c15182a503c6239485988e696230b0447147bb962a2b743dd81dd16211eee58a8313062247c48d88b13054a0a8c3dd51f38bd243e23ddd1ef0cbe115c22f8b2314462394473818b0df20d5c1af87bb087947c60bb8169021942ce8598ec08e571cac8ea51ef8626266416782c3162947b61368b10a3d745ac0ce51e98e0215842e745ef8be617ba8f3c4e30785469e00c9117234d4796015819883630994133820d036214228f1c6210c8d47862ce83b304ee171a8c3c081230d477e36486d90b9d47760918687090542563759094a3b7020c0428018a287450c19151d98c720af28ebc6f923ab06241d884e0a3a718a407882a8a3a33cd41a88f26a39f3d6c67c81df1d5547360f18e60a397472c8e68e6f03be3c1a8e6c1ed03ce39428e5cc97196e0784636473d8ff61cf2502c495092628128e4d1c9048208ec73051c99aa208d46974e719ce2350c11a8d1e9ce3090411d8e509abf357c1198e70a38f3aac7ad82331b2502be05789ec911f223c4a9848f1125223e246849b111d471607f844aa387188432440c78196031c0bf51c184763a9a8dfc14f21c6045c10d51bd862204640bf51bb82320baa8dcc6c70ba546de2d9809307390a9e07882a6a1cb0c0c872513f831644fa876c11921d943062f58618832312dc0c890e28ad7061c86086f7214e1dec19145698ad213f42b540e7811e06e413340e181c2039c00c41ab806e06aa16cc5b305b146d62c0821aa3670f2c78848ad93de126c45647a78f4e1f6a8d8c0c10529425689590950d3146be03e807b12f146b61f984308ebf445c13342d98126099a101c20321821d7c16c42a78c520a9a8b8c39b21c243aa3d2d1710f4946ae36386cb090a05bc823475f8eea1d7a8d4c0370a5e415a8d3c20b04c946068c0836ca06f1d540f845998e421c9c3a287f10b3240dc29587e0a34b0824875c09321d5468e36b86b0a2ef06448bb51a18092111c29f8348a33f046c0bf5139831644e2147c4ff0a0e1862107c20f051d46763df87d8a33719e410d51598dfe45628ccc18d0291465e37e908c8f771eec3ea84e0a32b03e4225519383720a3e1478018a323045408b80188e5f153c028872ea1cb0464872518f8d921b44358518d80ea164c8c5c7290fe5462631986e2a30f16841c045ef8bde1b8a8c2c5a104a9460e80e839ea3031c5c38e517f805201d28bec581043945ee3848747034145e617e86ed0641044617b811089bf126c37584dea2ef1c1427651758a4a0cc23f4c4d50fd145ce07180df00311f8e3f191718f7e10f28b7c08722cd45b613082670b5a086a8b5c7510f2145a60c99167103f05d408640fb81f60aea3ebc2bf02191cee04083828d37065427646278d0e121a09cc3350c5203c421e41118ce6044424d86eb030a13243ea87d70ee61cec40282d905ae04dc09c869b0d32207c02c85750bba02cc2c787eb20861d943a282050516189c2cf87e0a2cf064c052516581ee0ae28b1c07d07060d5c2e3516184e601ec8afc3212286028240ec20904c9171640085c48e831d0440e4d3b848234ea089c1130cea0b628aec21d0491456e29c81c0a2b3064425b84eca2af046c24251558a860d228a9c519048241e48a8d0850b25453e0c680e50295453609186870909452e0c19144a29344fc8a3c7830fba13828a2c6f70641450e3968782a283021c132513f8df20c8289ec12f1b9d44ee04390f0a2731be41909137a13a137a89ac5210acd44ce3fd85c6a26319ec24248018f0a2002897c7dd0ffd44b6043820921e316a413250eb8b66099286ec5370acd42ee291832a8e5f028c39785c6a16b1ed43c650b38fb21efc21d5095900a1f5a840c1db1cc141ee3c187dd1d8141763f087d4a0af1c5438e472f8e5e2002414c3fd1b85209e623840118fd20962d48262904703342fa829a9043003400a80e8903f1a6428a869a84bf0c5412f429386260a4a40dc31321d5206618a90dc902f42d485944dd8de2137240ac02520ad203e28a907a9013147483447fd8a2a42020acc4cb02b11f7e33c90948fa708fc87847c7848242ea3c3c02b20b9137e26484de88db132c2364381899e0e023c2c7870f091cbe3c3872e82c31f7c0b0473f8fbe1cfa3d4c7df0f511e5e3ef87c68e5b1f7c39647798fbe1e5a005c77900151d463bc87508e531de439447158fa61c523e7c7d30f9d1eb63e987ac8e4f1f4c39347b78fa61eda38cc7fd0e311fee3fe87fa8f4f1ff43d347bf901e1efa402c81b10311f1640d87c48eeb206c3ba47e190421f823ddc8210f751e8e41087a28ee720843b9476990421da23fac7f510091f363fa87cc8ee31fd43b847cb90121f2a3cdc8090f351d8e40487628e47202439147ab902e1eaa3b7c8170edd1d1640a87448e13205438447af902a1eba362c8270d891f9e41186c48fcb20a436247e3904a) (ReplayFast.packedGroup 6 0x1d1c3a7874b0f261c9c3f6903d06da41fc03880750b1e164c1bf84630922025c09385b70d160f142618e188a93142c27e8d1519fe345c51283f90e8e1d343a58d110fea1fb42a483571a1115269268347069210cc2a48d0b070a0d7c686454986fe1ebc3c985db0ae61d149288d0d0a92118c1b7800907c549462b9924f8b7a163a2a4c4e309761a2c2c685490bfd493611a8d00944b079c5124de185320aac6f0454b8a96163a925c0991b8d4926348849ea48f02646e24da186ae3682922c1272415490e84785510c0540f602d903c979f2f3c09688070e6e417a920c575045e436291fc3571d0d06ae29781aaa47b090486850cfa19e41e28e2c63b238948ee27f84fd070a0d1c91cc01306f140ee02d857320760daa0c8c303032148be05d828d245e068291bc1c9033948d6917819ea4670fdc4d1523187ea0362917c7650e8d433633190cca45b049c06952278176489a915c51f005e0682914c51f146300bc51852278bc60f82912c91f05e6222a518ca310341488e2ba8592a4371d3c39b80d2a4331bcc191493585fa24d24d1c4651345481639c80d8a3cb13fc2838612a0d311941f05067864e41bc2c74c1b833a2dfe5bf874e962f0c441898b1698070a8c0e681c9144d2f5601b8052979f10042ed90689793141c14b4bc3848206725dac5750ff92e0e232836c9697066c574d0850b1d2a0603a84952095081e169820694df09dc2c74a5b8bd20fba527c521084a0cc251cc5d30ac5285e05a905f0c0a12541f04a118a32163a151c2a3142e28e45088bb5149e296c01780231439296e90f8ae9243e296c5a58351144d296e28f8313062a41140e3819f14b6087c1198221171a29ba52dc74f0e3e0c4c18a8539038a00d482281c7243e2a0429c8a610e961fb429084290cbe158c30b85b70d1613c452d4a4f86260c5429c81c5006a41140e38aeb14662d1c0108b8303321d3c38f8a4e9707087c1108b8d165d2bc632f8562945b1484354920494230c4c18a904503e647c45168313062a14e40e29045038e2844575851d146600840cf874f0e3e2d1c01a8a4f94f602640294a1186260c5482281c7243e28445788403149e0d445e14af19792008c28d835117062bc25e4c51b143a2ef60178b83833e28c63a7878f064d284618983150a72071400a8035001a41140e3921f146228425bfc71f00a528465088ae995e20d4450e4a118a3600bc0cf874f0e3e1e3c5408a1121aa296a518c51b07ea03a40a38ae9005e067c3a7871f1502289c18b8a3095d32b8c18b8ae89503014c1a88b4b01322a02516c313062a41140f98b7f06260c5482281f3145a487c1a88b82976b0c4c18a904503e647c25d2c40f07dd2e361888313062a085c90d82149473285c51c82a296e709cc45f49bb858226ea59cc46f07d52cce05980d8966319144cc4af78bd2030c20e83ee94ab0a5c14a8505002a071251cca39174a295490f835117912ad602c80709493138c1e54a39949228cc90f834f1471292690f835706ba2e32515c58300ce0872512c021211d285e151921f142e142c2918525062a0c4c27e81bf038e071418884ff002608742808015053a2894006832d14560d5c5788bd5179e2cc420f9221004208ac5e1837b0d2248645da4a2b960e308460d8b39081a109c1158c0321a22b32512ca6114b628e452a8a1d144a28ac2ba852d045617743a287470335285e1518313062a285c29c81c5147f00341974a17854628fc189831521260cbc195800d00360fd4206841f037a295450b8a11143a292452781c7211e02d4097905a951f00441984a8590aa09d443f4a778a060de2533c7c3087928fe53b82a3243e0c44370817b06260c54849832f0656003400780110036103420f9221037a07140e385030a0a14e410e837b053a299c1cf8a3f151e05a40b8814b17862ef4542846511512a3e19a83571392300c2328c0e94ef0a8c90f817702d205c4849832b021a107c910845108b60afc0a589df13c229dc4538a85091e0d5c6074a8595022ad40978bc294ef05ec0b48313062a41140f98a77014a2d0404c887894eb0dfc04b906694d71edc3a74a3f95762ed45998a3f15ee2dcc1148059007202cc91191e494cf2a3c5338a8114ea2a145088a6b14de02cc01c805d211e488e38a874ea4431b5c0b8840d083e120a90fc313062a48762a1804b0389486e28180130389486628c81a1210a412a90bc03108560cb290ac7470e9e1d2c3c987270fda0dac03883ad0b1d484e21f8348a423016c3a7872700e9483e1c29048a41b01742bc836ca417016c03a52098a4a0caa903c5bf0b19481632f92038bd2184a900c311062603342fa829ca06300c481851ff8fda16328fec72300e1081e0008003040e1d9c14640ad877a02b256ec0d9223a180a151c2a315b91f5e0bb81690fad47de139896aa36316fc4354b298a1a2c7e2df858e962f17ac14b498b85e6262a54dd18b00e9288e02c80748f77138c26247238e461d2a151d1b123ee288c0108b1f162e148c0848a9b0f760a8c3a7873701b20fd41954b25800a014a151c2a3144600840e3819f0a322c9258fd1b1054647dc5118021038e147c0cf874f0e6e19ac0848a9b0f7603641ff83f508122c7c59485e923f7148430c51f9912e0bd445151f783f20a8a8fac54d133147be2c791ed89ea154a58ac0b51629))) (q (q (ReplayFast.packedGroup 6 0x33a42718a7519c20de41c2837f19b60cf401e803b01a6049c0958129098a058434585b880af41e43a587ed0e8e1ebc12080b500ae33a49288ce106f6118c1f1843306920d4c66d4057a0f21d24386874b0fda1d3c39387370e8e1ebc3c9824114c2299453180b509c629d4670837b06f211d41c2838708c6336c1f1852d086e10d4219874508c215bc2b8863f01a6049c0958129098a1bec3718659197607942a983370b761c243f2805702c10b8e006800f0022006c0d583fb080211b405a84ff0a1613f42bc8d971a6636440f38abb033a1d1c3a587af0fda0d5c6b9834706920dfc21982e306de0f8c231837b1af249446c184e3097612f4689c305049d0dbe200850b07f636440f3819d0e8e1d3c38f83571ae61d2c3f687370f2602d427c83d306be360c91d84e31af20dbc00280d300a6049c04b84c507961a2c2db858c85c70f34200850b07f634cc0f384ff157606743a383571ae613f41a387931a2613e41e985e31aae0d7c6c1837f09fe48ec6bc836f00ba34fc10d82e505c6121c4934d139b22079c55d819d0e8e1d3c1ab8d73069210cc3a587ed0e6e1ebc05a83e308c60dec6bc92511b06138c91684bc957702d410f822b047e34fc6b3821b05a20b6c6898d568af300340078011003606ac1fd840108da15e47578ea92046142c55d8da11d21368e0f68e649b43368491d83571d1136861af8e9a957715cc55d87210e521e4c3f9903d24a2163c1bf8e9b0b6e365627183c09577016c62c907f00ea025c74d812723ce138c262837f0d1640ea2bcc00d001e004400d81ab07f6100423684ff0a1613f42bc8abb1fd20de41ab8fd3070a0d7c7fb4d138bc648d41464abb88022aec1198f5e9577016c20083fb2012079c05a801b001a06743a3874f0f261ebc384871f0e4e00e47e98347069210cc1bf805b06be013c7fb806d09c6049c25e8463157613e41b74579801a003c008801b03560fec200846d03ce142c120819d0e8e1d3c3a587930f5e1cdc38f87270ec61fb42bc4c29813601da53ac573207a316453a858e8b7316342dd85b90fc915e620083fb09fe142c27e857906ae0d7c61484ff06f2344c05485d123623d2a689c0b524760e241c38fcd09c6344c8b383ca9a27173c37e922d098930a604c8c2924763ce22bccd130af23f947ac809918b1344e6148c5906be3f5a614c09901363d2a2bcc3570af2025c04c91e71e820dfc81e457989c631647a08fc1069210cc2df8c591e820a1c1288579024e01b402c8ee3043a0864569c2ff049d15e626284bd0d162aec27c858c88db006c803900b1d5a365467d824120f21d3c38f872708da3d7404c8ad3185215e47f38c5980b601c22bcc01b247615e47e84c299b2a33ec7ae80990152174443f4ad39eba16dc2e08ff50f77138c2c3c3cb078202248b3446d83be3d720d5c4ff035638bc7188dab18be344c1fc824120f238a43a3874f0f261c7c393846d1c220dec231858703be373a2c3cd1307f238a43c9846d1c221ebc2ed84fd0b0e386c91d8e050072014c04c8dce8b0f41fc00483e306aa10cc1a48e048af300e4029446d80b640f483f807106fe2b4c70d41ab835631846238c63185209042ed83f918ba41e43a3874d0e961d243c987f50fda1c342c3846d0b6e16f462c84e307820dfc81e857918ad11b6285846c8b0f078462545798a1616f462c923b18aa14b43a285870a9a17fa2a4c10b020a05fa236c4f10b1e17ec8f641ab8a0213fc28584fd0a9206ac2bc846d1c2a0de41ab8e09070a0d7c70f446d89fe142c27e846d1b460d7c6d2923b1b4111b60f38241033a1d1c3a7874b0e921c7c3f6870d0f7611b41af8e0a88db0fe470787af09c60d5c6fe834706920e2c1c68433088e1114925846d0b7e371a55dc46307c6001c02944798976046c262446d9c1e2aec55f83cd08f21b8c372846d0b1a1a2c684c4bb098a1e5e08d848688db2aec55f8abd0bb613d42b785710aa6191423644799c1e2aec55f8abd0bb619bc23c858d09ea15bc2a986450c8611b63208ddb0fca042c3cb805302fe001c087846d07c511e655d8abf0d161a4c25d84c51bd211e40a2817e95a7025c8f347bb83ce09040ce874d0fea1d3c39387470f5e0fe42ed837b06f2118c1ab87bb000a001c83f83e308660d247018dff09c6118456984c5024e013c0364ad38c7e1a2c2ff47bb83ce09040ce874706ae118c3d783f90bb61eec1f184330692380c569835f1bfd2b4e0f38241033a1d24386874b0fda1d3c38f84e308c218fc0298097079616dc8f747bb83ce09040ce83570e9e1c7c00487bb248e014a3ddc1e7048206743a7872720fe1c7c1c28053013237222bcce1306f20d5c703838506be38720d5c05b0f7638cc6d685db144a1d1c3a787650e4e342427a85791b7a06ac6ea80bb051a0b4410d821f1ba2026403841ab9c6636b451287490e1a1d343fa87470ea60fe471581e70bb62b4c0d5829f05312b4e71981e715ae2b4c6db924d1bc20d5c2a98e0706be16dc1a383491c3a111c1c684e309760f2c262818f233d37866f08db6a49b38cc34585ff1bc319146f04d09944a1d1c3c985db00b61d142968e07068e0dfc1b547bb9a1236bc1fc8da9249a1e843c987290fd615cc02d925324a2164c03a8da50d16049c3dd525384763662926d03d06fe0d1c6d04d098ae6016c0f38241033a) (ReplayFast.packedGroup 6 0x22cc6128515116e301c5478abb09122d941e78a9100b612ec25e89d714b21ab400e82ef0fce08ec2354b65951e22dc60388b3184a1b3436d8b6508022b445c1c1090cda44425b2c4d313a92aee54788b7180e22cc6128c1f040a2f9c36a86cd09a6304c35583f908ca1a445014a8f916e301c4598c25040a2f9c60f86d50d9a134c20f8c130d562986232869113d5268e2b9846506cd22de20684d309aa0fb487b8501151d22ce2129035112743ec3319110904f1c4c3c64809932a226424789928eb7107c1954205840a163c6034715845e2ed22c7c4d509a6135c1bb8375002e09c628383f2849b48143c8420595221f1c59d80590e2a2b4460f857509a2134c58585190482009c102824d04e2163c3ad84bd0fcf1a2c60f812723191d6e60f82410b1e09c426884d30975163e5c58c1f0daa1b340b5817318261ac40a7858e84e32e2c60f82410daa1b340728271085a304c358858f8d2e04cc44942719716307c36a86cd184a1ab4349892c840b009c38a8ad1183e090428c87c7167601642ba8205024e03940a3807518261ca439387f30e9e164c3fe819d0d16309430b8663170e078c52c4205804e307c12085190f8e2cec02c85750eb61c84394872720861fcc3a782050b1e06741388b648f8f134c26b80670b060df23adc0270e2a2b4460f8241156a1d6c81f8ba88eb71344269875b07ea0fdc1fe8c13184a1ede35484be8eb701642ba80270482146486a87890f22410c3a88205033a09bc5b24715983e034438a862517521d6c3db841f0ee91ede61286d50d9a05ac0b98c1302961aac34888ae8eb710943ba4625804a02d41ff862521a91c5626884d3024e04bc0968c1317161c5461286a909811c560978c13024e10043db812f1826049c26884d3097a1c543ad47b789a2134c3c3c68b09811dd626984d706ee0dd400784ff06611d9e406864c8eb7107c5d4475989aa134c858473389aa134c26b8343068a140c009837c8e630b6c183471b805e47ac1934719a23a181238ac4d309ae0dd48248a910ada2cec60f822f0a2e41c486a46c581024612312d0cb01a9187e30f86df0d9a173a30fc4d109aa278431283af09a2135c30f467188120ffc612859f180d189626a89e28c3f0f045fc4603860a1ac22f0d12f0b8d177e89987808b770d141a1800d09fa0cba2dcc4d509a613da2cfc5e921ed13ee0a484bc89ef030c1f644dd828e12fa21bc8b7091a22ca19dc68702460baa19bc57305af145c833428d809645520d3c4c9092e17ec26e91090c9103be37e908a81730b2415d40578166177406c90b9051901060638ba4803700c400d800f03560fd427b85db0082015c62380b5083e31e409780ef18e60dec23180b907c103be0188c47083e31e409780b50bb60fd400d80ef01731ee439c80d480af006c27b81ab0172003c8688241034e090402b41a7883e33d201fc03f035102e605c84f70a3a01042ed81ab07ea00c400d800f034e08cc62541a783421d1c3d783e108c60dec62b846505ad02e602084f70356003c01885db016a02ec626851d003602e40d0874d0fea069a171d1dd0906046c18541a787ea14743028c610d220b5a05cc21f047a08a462882e31891010627b81ab006215b402080b9016a311c62b81a70e8e1e4c09582d7883e317205cc1ab09ee01042ed83f50062006c00680b9188e315c28e805b05ae1d1c0d342d78a0615b43d787450e120f7c219833b066d069e83c8c60817306ac27b804107ea006c0d380b918e5069e0d583f50036433c27b90d1046632a2095c05b170503be1fa83e108ca10da05cc5b9086d01fe1208786808315b42ed83f50062006c006858302560a2405c8c4718fa319c05a8515045e01645e785bb21b2081403f80410e8901fe3f584fa80831ebc38483e107be03bc03f81a7067642643ba8040817304ac144801b00620fd42c1856d0bb614742f085df016a02e43a3874d1432318462490430e8a1fd412088090f8e436430286030b3e19cc373861f0fce1dd416b412b806204ac2f080bb016a31322f0c3f50a3a003400d85db0b06177c3a687f50c061814373874b0fda15b43a387450f5e140c1f083df099610cc33883490bc209043fe8625083e3242312c62500b21f1c384859f01de01fc0d3833b0e321b122f0cc9319b2016419d87088bbf41e40d082d58452324a095c00d003600c41fa85830ada176c50f8c4718fa319c63580b50a2a08bc02c85df05aa16ec102812b0fda13ee3fe8437883e31e2095c0b50bb61ecc39984fb0e1e0f7c82f80ef00fe069c19d812b086d16ee281856d0eb61d643db871509f60f7c219833b0b75177e1468767248116ee1a48c7089ef006c0188c63016a31fc0d583f519fa13dc21a45b980b602d4097846501b61cc43c987af06da15e627c83e089ef04bc20f8cf688db016c2b99214886f1c6438d4435a0b641e21b7c7af0e610cde1a48c5482530f342448128865308f40d042e385b6086a0d5c03b0655058633d847e825311fc4d140d38432140c0e040578802176c05a812f20be1cc439a87af0e9a0f843c3846308ca08a466f8c93007b160c1bd403b8062006c008800f001a0f3427e850b09fe14941948523131e06ac1fd8401016a11b41718cfd218e209c5318c45048241e43a3874f0e961c2c3c987370e4e1fb402b84f909ee177c1e885e1249e)) (q (ReplayFast.packedGroup 6 0xc9c2968baf0e8610bc2ed8c2680ab1b7c36685cf0016108c26e874b0fda1d3c3938233004e144c26884d309ae0ddc25e84bb06ea0154093868b0ada01b404b809d078e481c5fe403580161344269803501da10e40138469046613743a7872708460f4c5f5924509790f4e0058513004e08cc26e842307a613ec1e84469806a03b421c80270016144c5a88b690482152c1e9c57300b60f4c29483f5085610b4234454b8a4e28a226ec0270a2608cc0f0819c887310e400e8a2088732c34076803500161b7c36685cf09ba10e41fa842b085a2fb45b78bb30b7e08ec19b443987a62bec2a584390b7e2b922a5c5730a1a134426b8b5b04762c7c3f8872718b2025c04e83c917e110e626a84d315ca2c3c11d8439049e252c4a683cf12a1137601a80ed0a9615dc57d800b0a1a134426985730b321ca43f98593217a2c7c34584dd1689166602d84d109a601d409384bc8aef152c076803509a2134c11d8243168a051c25e454b806a108c07644698e8e1d3c3c78327173e2ecc23485db0e8914ae3c9903c8a531344269874f0e961c9c3f680750b26049c34584be89f710e4216800b148613ec1ae8b96835314bc01b81db0351149e289908288cf144c0ce434b97a60d2c5934439828e1344269842d0f6d0f4e20b85b886cb062c37c907b064503b60768a8f00160d4c56140ed957e00d40058ab901da0f4c559836515ad0f6626a84d7147e0d121b2c4d709aa0d2c54e8a1b006e076c00e87e7158e016c295850d0ae60d943a38bc315310d9638483d90e8903b655c816b02e603b40a4836515660f4e005835d14350d9602d800b0a56134426987e7158e107c25d86a915ae2b6c28685730bb64602076c00b143603b41ae8ab281db1344269841f097900d6005803501da2b2c55f852715b62b2c55984030a1e00a419387890f26016c0b5817302960d941e9836c86cb14ac201850f00520c9c3c687f50f221ca43c4805b09aa131c269846508ce2b1c8588aab0bba14a432086430e8a15dc1b287e50f86152c1a784388a97134426a84d713f2123c458452b89aa135c297852d153a0d2c55c45298bba17f43458695092a2abc03a821f061d149e26a84d309ae22dc56384650a222ae44ef83351391144626a84d70b750f4e2b98ad681db00d4076842707a103b61e980350016187c07685110052149c2948bdf17da0fdc2ed83270f121d1426a84d70a5e14b458e834b177114a600585110a560d74294452b80520fdc0958799064d14a630f8a4c8a4f0f4c01a80ed0016149c1ae8a428a4f00d41e980ed001615cc1ae8a5e81db002c5cb8bb301da19140848b8088d3135426b852f0a5a2c6c1a58b9081db2ecc30f8b9f0016016c28783f908ca176c263852707b60f84076846902561e7438b87f50e3a17f4294852b0a5a1a3434787e28a4f1ecc3cd836d08d315cc5d743d3801640fc5d1835d14a50f4636686db170504a6590834b178d00d60058a81112640d43018129174600a400585110b3e300402d84d509a6135c1e889d313aa271419383d507ae0d943c487090e8a00d419c852687a31b54014800b0a22167c600805b0dbe1b3426884d5182e0f4423483cf07a627842a585cf13c5152e2b984d1098e135c2db85bd0dea16fc5fa84db078e1f543ed80970ff6166462c43d18ae6144426a84d313be0db41e887930e2e1fac2a5871c8dab2c141208c168253180c36a8aa70252167c1ae8a4c82530fdc0944aa78b3e1b54268816b02e6134c5cf8465025227a424b849913d622a40a78305175e24f41208aee8c072fac2cf8bdf17c62e5c1fb86d50d9a13442698abb13aa275c49c848d091e277430188a4950310a45658abf15ae016c1fa800b0a1a15cc5538ac708322acc01483270f121e443c587930e521fb41b68b3315012a9e2b9800b02561e4c3f58aa71667090454c4aa78ae6143458f8aa68a4f149c3338bc6961717ac568c0c105352aee1208afa9503016c54044fb89a205ac0b984d3206a13ea548c5db0e32417a547c6df0d9a134426b85cf07811c463da87108fcf1354269841307da43dc00a85050ccd1e1e05283c28e1f1c3c3cd903c8ce3442432642058c0a01760938786801708145f38c1f0ae62a3c5d4800b182619c4603846507ee1f9c02e8c250bb60f84004800306da29663cc90d280bb017458547e78ae61ecc3da879b0f1a0db400090d280bb1f9c5688a8f1752002c6098671180e0fdc1028be708ca307c28b8573005e434c3c4878b0f261ebc3f6836d244e01745bc8b3b0bd6030414d82db17161a5c11f85928fcf2a3c5d4800b182619c460383f7040a2f9c60f8573005a434c3c4879302562a42338c00b1826307c5478ba909aa134c8588b790c3e2b44016840501660934869461f882216e2005c6710fce002c004800114b21e4439c92310ce1002e52c8791151e2ea455d8ad1005a187c1028be7183e15cc3c4879306da2ccc60383d706d6002c19a8bcc8017135426b8345006a002a599ca8f175200b452c87910e7219c41fa84d509a642c45998b789577108c3384a598ce20fd460f8a8f1752434c01687e788462b42338c67117f22a3c5d4835b14b119c61d08a9109a6134425e84bb0912307c5478ba90a2e08145f3857300b600a43f3824304762e2c0a38ad10ce244e44eb4a8f840a2f9c60f85730c3e1b5436684d109a6) (ReplayFast.packedGroup 6 0x324674b81df19cd31ce37c913712992fc637a84e097870b340ff4b5b8952121257dc15d07052ad65e18afa92332ad45f88b5b04da2462635c35d06ae39e25bdcb7b02fd315e0178326969b2d345c34b1b92860b0c4974603806e180a57dcb1b15f5313607f82ba963709f458d4c49805e067a3bcc7790ffd311e093830e9853364c62183571ae1309667c8fbb06a23f3a298d1ff0e9500fe298803e983f3de465a83511f092ad65f88b5b11991c8e0138723156901ce01380730e471c8c0ce4c1ba0ca0db2609c02b03392ee6118823504663592587c4092451213e5dc8b0f119a09fc4274be7868e023c130483d97da012c2d98742907320fc41c83a9875220f25e1c27d178507460f481d118c9088e5f38222980f107c1964bfd9d0208ec6914bf984763a1a5dcc27d17712fc613e8bf097eb048c1764bf184f209ac46e4bed809607025f5cc6503aa31ea5c3cbd5170d2e2e5f58b8b044a392c1ab8e44844739341118d3097d731f41128c6697cf08ec1128d1a97bf3a6411d8d2897ab09f443fc27b10fd2cce36986cb1665069e31181a696f705bc5bd826097a7336c67d834f199d2f3e024844706912f36135896a978709ec1358858977309ec13c883e976b37e43208e30975316540bf4b87970e25025c1ce69170631b25d2c4e30d552e1e58d916f170d2e5e22a8342972311341a14b8b9d5648fc63e4b8784ea24525c1c3511cd5232646488c4863f202c40987690f0a0aa40aa831e96f70b7c031916c96f30b7c10d48c9866a23225b7c31f0ecf1d9c3bf4b69830a19c25b2c33508792d6e13a8281117d2d460c58b3a969b064c58ecb1d169705d40524b4586ae0d747d54b3d9d8242744a64b3b8df2451c4a64b3389661aaa596c5b3078d19d633a905c8ce319c42704b27835a02e2590c38720912c7e3938c58963b13fc27e86e1123e02942cf80870b692c6e142884680ef188c326407380ee00040394b1184fa09e447d4b0f850a0a044184b0d901a1fe2580c66b0ad12bee427827312312b9e466854d119d247e0b1816f014908e649682f5123d08de5738239046e34c2573cd21047639da572c4e3097d2b8606d800900e92b6e0c780a495af02642df884e958f096c10b46038042180a2bcc3b30af12a462008a90958714645a54abf8bc648ba21ac0270869015601390ce8083015402041b1a1b606c255dc6d323712abe0c3915e8d1b061c34643d58a2a0f52555c1d717a9069e37381a6954f14545e74aa1803a30a254ed1c9238d2a3e0c391608bfb03242fe4599830a1662540c027178529a6015819e88d30fec23440ef862203ba51fc029064d28c628b904a940b123c502456b850a15aa3f3c22f0fcd1b5607e86d48a4f008429340b981ee02e24e4c411224525460c1917889bf061426f494d8df2403220ec41d23e524f6269902a916b0c24187811905d922c628f8405146113ee20084fa83d7472c0ee81eb18f5224e47983ab11f11f9e02c90408fcb11bc1bd47e3a2da08523edc5330a6a1b8a3dbc11b09051e6e36c86d30bee44323cac79506be0d4c66947959f920d54676475780920d123a2c16d02ca052a3a1c53b068d1cce022817e8e3b1c7443e83a713951c761d883a310e91c5e38b83b1075e21fa38bc87d076627b236ac1b305751a3e0f481ef23991a36139831b2152439a321c18f010a05fa320c403081238a230fc68d0c3e190c1ab86408c3f1a3430f8cc506a6332a346c68f0c861a34320468f8c3e330a346c64306be3e8a320c6411f5d190e1ad86428ccf02cc21c464386ba0d447e2464186be0d547d4461f8c3e339c1a78cd08c3f0d641a68cd68c07073460d45fd82e605c42dcc5ef0535167e26b808902fd1666247912a8b271f2c3d9458f8b06019c258837a8af3166c03e87830f021cb43d487fb22c6028a2bbc5ab0a11152e276816302ce121436990468a5b019423b837a8a531b2c36986aa89f700ac54844dd8bba0a2a234c0b520d110e6015905b033d10de05a8b12885f10dc45a412b88ca15e4095442b8f2a1d3a074c0c101d1105690d81a087af2c440cf43d38fda162a1a5c109006a29a219cc42309790156207859e806b00d402a8a9881db10542cf40358672015401a800b0f8e2b841e98b05069603b4577434b8aea08bc02c850d00520d2c587861f16020fdc86a87570f121e443c582d10f5e1ca43f68b0b00ea164c5738495244d0f4e21583d315dd0f5634885fc87a70d3c1ae873314790d2e201871520de435219cc055161903b6213877480ab00d400583d300aa2b5c19c80ed0b1e302a19cc4d509ae14bc296834a81db0f543e380ed0a26134c26b83390ada0dd21eac7c701da009c3a3852714bd0ce6821874521b2178c2ed82d116f62c2c613405587a615d402c80350f8e03b402a80270016144c12484d309ae163c1bb837516b6004c2818667169a14b426a84d309ae24f449b893b07ae0ce41ea9056885710ac3ba43d3806a1f1c02a8b2c81db09041148b3c80ab002c26e874b0fda08cc28980350f8e1b7c36684d109ae173c02a8aa115ae15d492783c115850156005805501da16e426e874b0fda1d3c3c78233004e144c26984d70eea0dd42b68b1f182e302c5d783f7064d03b626e874b0fda08cc28984d309ae163c1bb8375002615b42818667163e0fd43a7878f0ea2009c2898c0b17a6)))) (q (q (q (ReplayFast.packedGroup 6 0xb5662182d518f9257e120915092bb348c1a88d24819b17d4066489588022c52438c5171f7d21b61a88f2e90d33bec77e8351192d219e7948f3706a232a2432cbdf046a36041198bde9053396c1208d4a845b08b441448619cc23b6c1158f5a90bb088c49048539da608ac72a482b9cae08ac76a436390560d8c793834d1e6920ae7908f2f069e3d1a116c22d1dba089c73148299da23c641158e528bc31bd42f045df8dee177c8a547d59baa04323d1cce906b20d4c7bb46df8dc21b7c3b5c0c707d91d062a685c68e4738841fe8df68d6f147409784fa8b331bdc19143839052372a1b1c35306b23c72175d14721350a4e1a88d6e8513062c37c9148849720048a241a784521c8a05cc20902320bfc175407784fa02e40ca81a71fee01da107c3a10ba1069e13e86d91fce01de43880b908aa169c35b81a7017221c458e897d08aa169c379820f074217442a38076841f11542d3859710c2216c429874110c9069e43880b908aa169c2cb8383205502e67e28b1d10d22c7413e81a7051203dc5b7824b031640ac37888710b4e1b6405c82c922ca208c43685a31f0a1b54369859710c22174429882b10ca083c31082930b32219c38e812109c2121c3ea83630f46461a107c501041e0922125c18d060a092a144c95d12d209f44388b6f12ba266466d876b04e606242d38963221a0eac14480f912be2cec44a82ef12cd092e7fa824a92bb2c744ae886892cf259c1254cdb8b461574124821d002639da5b7cfe9034f09f47d18b6f04fa1b647f381a712d2069c4cc827d0ed62b4c7e041a79f4609f40d38b6f849e09241858967831a3fd2436c6d91dc6112a0d3c27d0db23f9c58e8869163a40ac4be8967031621b442d81a708a2218a4b3cb1d10e2169c5b7495d963a25f413e895d19b6093a4aecb1d10e2169c38e428984e6259c4b1895d07560a22815cb1d11013e8e07b81051f4607d27f4cfe904f94036185824ea01705b40ba806920593f9e1648fe69fef03dc1248ff58dc21b7c2be821d1f56017c0bf4fe98602093a7f3d1651faf092416d824e9fa712b43554fcf8bf6125c84a495f84e6257c5a84d5d9aba026465a4fcd904647127e5c4ab22ad3f1613989609f8309cc44a8cc512d93eee8b990f2819b03341f84e0b89521aaa65dccbb06a23e0a5b7c597133221a4429886110ca1bc470546b78b2e09cc4b189670d6e25723b5c2730586257203bc76b00ed25f64cc82c310b525e631182c316dd19c60c4867092df12d48bb46718de20ec4338476b90221f0c43288610ed6216a1c1c273235e25bc4bc838312f921c64388faf850a47da438cb1d150901de32680770c4221c24b4c27312d10a4e36c8293221934f636986d91a793eae0318f8c915b22b44fa4fa98c321aaa107c20f1ef23e325b7c6f316dd3e8e0238e4a9f1b15f410e4b658a422d927c2c00f22b93de600b829a9dd714ec1a14b4b82ca2d2a74bc4fd1d2d3b8e025874285271b541494ec18492093c17f821c9d37092c174821c9d2f13fc2da4e69892a27a24c1c62113052c760c99167010a39a458e8b651ced3a4644a82fd12d9257e179895e9cef1b8436986df0d9639da725c6e10da61b7c3658e4a9d1315ec1bc4e819f960d447db4e7981120f0273bc1ff03f20b247254e698152172473481fe9c17062c7054e69a2ce021405485c90b4a0b240e281f89127224c41b4b7b8dc21b7c12d825d16f5393637086df1c3a34fc8394c93801a003c04a4b8b808a0d1a57dc621066a2bec21e496b8afa0862110cb8b044208d47758ee106ae324a48cc0a5010e246243fc06302fd09f6726892104fa21fc8b7896a979b09f45e64e4ba1ea07124b5c92104fa09ac726896a9b4b24847258da49c9b16a44b08e4b84d624826edc29b057922762fd889c8ceb05946ed4599899219d42cc4e2f891a264a70ec57d042d16262c4899a9abf39c46af4e1b84b60bb2533d1d30c52299c3b64e15990e077c71d4e0b87460cd470584e09c2314cc2b24e0b8f4e1cea6b2c3b11ac91dae311876a9c130fa42fb4e0783120eac270491584a624526ffc5050a0e16d26fec4ad213d378615c82b701fa07026edc175015504de24e81369bab03e42304b658a66158a2bbc5af0aed0a260c586f90586138414487d887070e9c1c1476b81e22d92144c80d051217e48e142898c5203c436986d90f7e1dac1444db79d0a0d4473f46b7874e01f41c142a78a9a1544466428988760a9c1e682890bed193e2f486188c97193c35b864a83d707ac0f491ca9b5709ac6d2c27b10a92e9636586d317492d364908b4d0b5209ac4b04da18236052a34cc5fb0d3133462d38cd094cf0cd40788a6696d31bc45b44d79892e25126b2c3a3109134fe02f82189a7b121c0b6844a8e8302041c1c0f1070504de34c8741026d236e135827911b50e0e19a86290705348610c805f0149346e0f081c919153386670893e99d33e347c2834f1ef110e605a843899cf0bf44484ce1874624da66fc1ed03a6077c71f42239a7a088a66dc2ef16a1335e16d821699a7169c1e14cd187861742665c3a7126d2dce00b80150129210e5b98ccb04f209b44214ccb96e620c4135883296e709fc13d8b7281ff03fc15e489389b2224a3d2c0f108750e0e3d28382998b126c17e8b3c99870b0c03b4c91992207b40f08c74823b121423f811d07dd) (ReplayFast.packedGroup 6 0x28d453e80210bb6132c266809b048241e43a3874f0f5e1c9c1f1800900e12b665498bad15b22bb258cc5c116912b66280850b09fa132c26489c9087e2ac41a4828d005628d400a8b1907de07341fa840b033e2e843a786910f9e127a549c35b069a297428084fd0996132450f8a3b005e298c52589c9087e28641a4840920c200543c683ef0f9a102c9248a5094c7132c26683fd0bb6434c85a83da86cf133c265857306cd1ec602d83688f571eac5d8835b14c51eae8a48ad914c60d7c1aa8c2317ae148c29b832f001a0d24549843f013630343d583dd07ea42ea3d5c523099e13243d887ab076e16dc2b1844f2175455609784a087bb132c26680b507b9452e1b487930f914526531835f06b6308c8188bb08517178c14551478ae60db25f8c51f246d10f65f8919d087931ce0c58c72a28b38748a1ca2b208d44f6304860d0aed404618986310dc50c8613d8320807b019c01e45438096150a6dbc55b0aaa142263dc7050b4e13b40b3839c98e340440e24c6b98e231ac6db45438a860d1a638cc7b18de0d3c638513785c246d2883c5a920a6441c13151338a0613fc2b34ba99752414a045c0130116070c829512f8bf62662895d04922120de22f6c5f10bda1b8a891c6330dc617c42254e7b87f239ea88ec3fd1d3944260458264a20f022c10d50ed938a0cd44e950e7a1d214dc5c5804b20a543662f385e50dc5433e0f9910ea1970cac2919120a17319f41764321830e0bec19050b18e024232854c5a1034a439a315c62d0c56142284cc5a923d1028e0c380a2a1170b2c40d465b98b2196c81e40a3a286028a593c631164d420e1428598a0e70ee42d387050ba91bd637a9072a1031bec355507b8d7e171a839c189076a138246ec6fd0ba520ce41988dd04e620fa838c3431dd641a629f86e29fd31f6c2b14fa989fe141c7d44f8b9fd215a265dccbb1f153ebe1a88f2a950b3ebc5424833850a09d44195067851a099c2d98eeaa0bb0fdc2019000a0b7038c06f8315222e05fc08b91729f5319e47d44b0d830e0c823aec54d0b3a2c348f14579830e1bdc2bc832084af167412b875d0e831bbc3a0501589220f3c7fe47bf8b361bbc2a685c70ff21ffc3df9014a0af450c050504181ee0432815c02b2436067a813cfb707f63eca80ac7a915f53fde2f483ea9fd307d429c85629fcf14142b14989924a0bc44c44fc38a9a19327e0c50517153ae675c8f251eb210246e64fa3880a3c8a586cb0d0b8d3e461a48045208d3e16792835d19491d9e3b383229e6b3c947a683ff1b993c9e018832c9e3b15fc1ba4ee58da61b1c2e74ee38da61b1c2e285ce9dbb1bcc175c18b05d53b6e2ad855521493b5607b82bc9da31b148c387618f521d822e2c5570aba429206ec6f70b8a0c7206bc51f07fe10da001c0dd0006035a766c5370ac93b260f98b009d7f077c5404b298ae608d45944ebd8a662bc2099c12f0266370271dd13d1aa133a658686468f4733a43d18f7f069a3e1a27dc51d09f52aae00f8aaa954f00945534c8d844632325adc67b16b51cee2d0873a958f15f45634a818a322a02626c63b18992fb62a18bec9b030c0c876472f87661cba41ecd2105820b144dc45e18bc22fc229ec53d107923d64b388f48e870e2c3a14d3b850234de13a88d4832f065c2764c8da04e323469b82291aa51d5669d8e3b1b0208a474c41f183e21d543bf4c9d8af60dd24e6cc9d202a0e8c4e645b58a6616d264ed01513d925d61368974839f073c64e4e31893e1f2c3c54c9da0020ffc71841cf87fa102464e81cf1c4532761fe84091b4d0e0e64e8383220d3ae675c8dd30806370a75cc407080a3caa4bdc26d050225ea3cac7951fda3f0c1ab8ce29c8f17240544e3b9a763b92477c2c311dd029e0cb83bb014d346e04380a4990f38ec68d81e7039a3b220dfc53d037d2fae5f58c869a77391c1158d3a9c8f34a41178e469a4323f416188ec99f3064c05280871a413236813822b1a6d319e65481e71cc50156059805492c7258c117824118cd322e6458ecd1d56073467c4c8b991631f40e78c8c9917079c6454c4188060c9a61bcc37069e3102737c35d06a23f4271fc40307ee33c271dcc8918f2073c6794d359a5e073469a4d19880648a2616cc2d039e31020edcd2f03b6346268dcea503b638f266fce9d1b5210047544beb99be346c5f54ddd91b209d44854c8b9c82076c7554c819bb2378c1fe8ddc98cb078c64041ef8a3a3d7a0ecc1ef191631ec63281d918d9322e71d81e50396322a71dce3b196d07be73781ef03ae078c71f4e6f9d7238dc0ed8e6e9d73079c0e68ebe9cef14f40e04e3b839e320a6fbcdf708120ffc7c84df79f0610047bd4dd59baa314c62d83fd18c537566ea840907fe33c26eacccf0802331a6b7c5dd0c09321e6b78ca7190e31a26b7cd6f210238d26b7c1e7039a3ae266dcca703ca31a264ed107080210247914c8783ce073c6404c2f8bb61812135c26b11ad2f7e634822b191d21b64368f2117be326a436c86d17be0d3464e486d90da32825efc35506b63c7259dcb3b16df32847a3835d1e412cee59d835906be326a59dcca706b63c9a58ecb1d194e32741a78c9a963b47441ab835d1e392c568ca846092d32c5458e896918e92c760eb81e31c752c5675e8e6d039a32d24b4c1cb190d259e2a8854f13e5258e617822b1855)) (q (ReplayFast.packedGroup 6 0x7245754a53804a04b403a48a58a322ba454047c794f60c541888a2b1726089410f8bab15d62a0401387c5963e1d3a3dec02100a508961888b471756089453d87bd04da09d418a8217047615b45618aea8f7b2d1c5d58a7b04761f12112cbab168e2cbc3de82250f8b0c5448947bd8546094c59745fd8cbe44d2099c0f706261b8c15e82e70bf904c60998d0102623512381c8a513ba126c4eb43d980b21c22094c12916090dd626a84d7067d04a6529812917c629ac26984d706ea0ddc27f906282530f6460c851d151a04a40ef8b608253016c09480270f7a06743e2874717461c243818acb206200d21ecca8d004e1ef45b081df01320f645e38357001614843e38be300b61f145d1807102521c843848703159600c481747c78f8e2cdc0d38519182d0f661ec8a6b8f8a2e8a1ecc52507b104a626a84d7006e00e409447c589aa135c1ae835100160cfc5e343d78a3a0f5c61747bd982e08d45b04703816a02cc5bb8759180116c605a84010bb60f822c9c49b030a42520acc49102b112a63e287bc86a70c542d886e2867f14dc1a140098e06133c26489cb001212a432e870314d61b2c26684c907422784228833f087e0e7404483530c261bf438b4353899a132438189e1067e10fc004852506a50cfe26487030742002425486c90d8e1b2c5358ba1099a27842288a57141e0dc4904833f0a1214842c94ba193be200a545c5210ac5277e26584cd08aa277a535c4a9001229ac32e920915162c6637e86169517140428285630b251c0e254800914d61c0c37f861694d7116c26684c908a2278252bc397141a411a507ca09073912a652b8a0f095229aa541c1970a120dc42424a5793a2283e0048a0f0842115425484cd13a5283e1d0869a89530e844f6869b141e27b454184cb099a12a44ef48a7899a229a507ca0f0c7e295a174c1230d0e0ba2507c4c9099a283c54189e0941f2a0c266845f13c9164e2c98a0f174d0d4e2908352950711544f64a5787ea185c0044a0b8a4a14221acc5210c250d4e505835906a62e3a506c16f0726121a504c175089527d60b78486801300244f6c4c913291eae23690788c4f048c313467f88a227fa004c45f08aa1eac26680090a9612a425389e513ce17ec4e9454b899613344ef400988aa132c26689df00120e8427391ab0a95139e22a8a0c898f131c89789f4898f17ec4cd41978cfe1a0c284403b8b4e411a004c03b08aa00ec004819708a20caa0cbc03b0992139c3d58197098e133c26489cb099627a401d84e700121eac1d0843f07ca0fa44eb857708060e745458089217e2942263c45113ae0ff42018bfe832f1eac27384c9099627a45d08bad0d2227c433d86ab0dfa2c644f6403b899213344f0803b099a116c4e9403b941a139c01d80090f56132c26384cd07420fd45048a5713be27941b887030caa13b40cb816910f20ecc4f185a71b6e19fc3714a57874217ec0ca84ed0dfe279a506c4cf099a271a505cbcb069a2e9a504cc110806101c5d38acf140300c419849d1899a13244f044e789ce13344c844e78076002426584c709920e8450089d1141228341ba837b001e01841978ba714162a0c1ce84e714ad2a0e26584c709921b2c36985a71fd2114c4f44a0d93a228045414a0993a228045068a09150701941bd4a0d93a2132c26484e789ce27a2504c9d114020dd4504843f074228340bd86e10739283650484431402131c0bf80610fc928264e88a010f56132c504842306ea28341fe89d4941b131c5068a57069a2efa52bc447072605fa504c7ab13a2280426584c906f601845048ac5081227a422689d49413146c1fe8a7d0f6a1e3451f84c7141205fc223834d1505274622a89d0941f0d6c52b49d188a21eac4e8846f141e0ff41ad8a4a93a3115461183f508ee11bc500803b00121eac1958ba7173a100455889d11416115c08387e907262c5451cc5351471308e22a8a6b88a2283a51cc6330a11283e26489d694031eac500837113a3133c26489cb089a12a422989c513a217ec4e74a018af615fc2818009140228e419585b7007600243d584cb098e28e440184e508a6158c5078ba70dc611044ea83fd180928e626584c9089a27a2500c4cb099227a4500857b0a0600241d084e508a628e2500c57b0afe00ec00487ab0996131c1d08a0f1006113427285cd0dc628042208c0506560ff45d34803899613244f4403b8b26200c2c9803b06be294201dc35f00121eac01d83f5080e0cc40188a1880771eac287803b0b7a1a4454987cd0f9e1fbc403858b09f218122c9c3590b2528ee0488018942729ac53e480380121d6a01dc00906b20d7c5d6832f0656284c00d90b480131eac0048523007630741af8a5c8077200c29185011476301401d83e3180e304251dc40d065a004452b83ef06aa10fc5e5480386be0d4c27e8803216a0cb40068a3b2426292a401c50b00760cb46118c07100542d62068a4a90070fd42ed8a7d0f721ebc3a8880307c642d42138ac8a16b00ac9214c23980e103458183e315fd30364e48c0897af0e4c5c5400980121eaa3d8c4cf09961ec25d8c40900052b6620b90f89527132c264924894fb132c26685db07b5164e1af8a3486df0dbc82f4009952600245c7835514690f8e26584cd0bb60fe41f1859307b50f8e26584c90d220fe424f400995262b645ce8bad15da) (ReplayFast.packedGroup 6 0xdf21a6c34d17360d44523434d869a0d5451b4c578a3a35ba126d061005a09325bacc490a3e45ac62b49bb858a26ea4f5c35d0015275634884fa935b197c888498d8bb2176c2ee90f716e9254e24b848b12a50536268814d13291236441848d10f5053626989eb135a12240b5817301ca053417789d516a2135c1d1898c93ab134c4ea89eb9326122c4c749d5857e05e40b580e5021922a645489e913e212444eb48a99152125c24589ea9153277424689d49143228424788af091a22a2247c48f093627aa547ca8f13352dc6851893e935b13442698808914322844d647598bb617745cf875916e141f6196832b001a41f203ec07d0b4209cc12a51d185ea2cf28e6c08d01220382413c51b08061a4441390d29c5f103485d4a8f9c5e2652450ce6911411bb63768a8ea38f1c148e351c985de470a8e3c5a70772174a8e1c18712f146e61a4861e831306240504733a44640e4906404980921cca557c06b04f62aba8dad191029546c603385830431462608c9188875b063487e814887530eb41d447c58466026401087c51d7d46be05a83e08c071464301431f8de6330c1618623063d46068bd85ce97432e842a18c4ca2f71b64365866ca21314243ef8562a0d30c140a8453b8a7641a2811c54d23c520568bd90228ffb41246118c9d22111c9634884f08c0b205434887250e521fd43f9860509f21ff26b6c233046a35b28bdc233046a365a8b6c17122f515e61428578a15316748c041cb8392072a5d1c6ef17453f4e33d8fd297e300bc5f8426f84de42a275ec5211d792dee5bd8e34980700bc8b64acb8be22b2a50ecc0314390d0604883408653009c1944b618a362d82841c425241139360c3908294d713445354c7b877231ea560c00915812d560048b54973300245cc4a45801229125fbc00917ed2fce0048bf295fb002457e4a8780122a1a5fdc00917f52f6e0048bda97df00245f74bbb80122eea71ac57d1c9901062f4804099871bcc66141d78f4a38d472881d718d146ae28b858aa33f02248234abf88be2662257c11b095e453a2f1c0291445081e2f18207157d42e685c8306985b01f4051462980a2028a0edc1db185a30aa0acc62902b13b761d88edc81471bcc051519d887e0a32056c08901594656329865d0dc5463620283ff1f1d4626181814ca30f0ed442345458c5a151284ec3b110c536d62d3866b1f0d281e34086851b6d124e249849d0932281a098c1311b693f3e2d38f878e02173a42cc70120a920ce42c88329eef121c240867b098938e61ab8f7683ab1c0489041cf870636cc71c81d5039d0bae37c82ea996f32c41a78cb69c0f0d441ae8f8699ab117c1e54aeb8ac207fa4b1c7010ac219b23d2c1cb15d50b564b182d48edf1dbc3a446738cfa0c0476246498c460b0c32444a98ce6062c7e741598f4a12a40ac47a5879e1e92664ccc919aa0d3c6794cc580ee173a3aec18f1a351bae377875c86431bac190909d1c0d1cbe1628cc485070a0c397510185ee44028c2c3c1079602241cf51818dee09d42e3517b82e61b8a624c51f18914256013805b22f51c6e28f871a931742544c5517980421464574819ca2db147c0ce4d358da21ab226fc3c91e01076e0ed81e71a69136e37884da8223044426f51639b2233dc04c8f58a2c33fe41ff8e28a2bf169c1cb515d8cbe47ea8a4c3571f4d1ad604986b4a28b13f428285550f8d44d62f883eaa1bb3c9c0a54d379a6e23e285fd02905b142d60c691bca12b0bf48fc498b931647e2845c27f10ed36860c68da0a0f709fc43e5063893a22aa7e7c2f51f9d40be4cc88df11ce0b0c5a84fcd8412403273fc2ff1b7134de4448cc511fd24462c082e1043923a669b88e891a720d413988d290d7244473f886a92230a041428834920b0b647448fcc875724141d589109f9b41241314fc38bd20fc2761c05f00c21612758c6090c1a142273fc27f11d1215e16c904884db09b413f88569c733ac471c81d51cfd3ac60f081c91d8532062838c8090b30a0413688589bef09fc136885490b309fc42c4de18112020c1bc4d3b918609fc42340778b5201da3d3c08704cd06ae0d5832c8deb1e9c37a47d38dfa448211ec0f70b2108c6177823d046208da11ec7d31cc608f46a940ff8c7603fa108c2110d0a0bb2640c20d103111d62bf847506f531961c28542984700f48758376983314142808562982f11dc09e84bc9803070c822804304c92f8e231803c94ef48ec1c2832f001a003c53b834697970e141a34bc78a461d6a5d5c46f07e12e9e318908a974718847e1461b88ba186a1a0c5a706820e725d0cfcd20d5085610a808d22892e4e27f85070c352dde142886296c3100c51f4b4789aa462259bc5050a02159a14ec5ef05392b762ed80b515b90ca628e8328965f1bbc3bf8781101a1fec83d864c943b0a8c50e81d315c52c7e10a8217002e131a2eac1bf208a1752582c4fd0a0a186a43fc21500be21fa0e5c1cb039a325a575cc651d612b2e23883ea8f5714643d54ac39bee3202263c5030a0e0a6c6f0428b898e263a066c0cd238902ee05d828a938715642af850892eb34ec4ba88fa847308e417d82f113852a360a3824e8f57009c12087aa94f7140c27f856294d70c5438285a90dc528ce29190dc8f8f44342e742258f8e092411247c7968e29ec3e3809914651f1e3e38b470546))) (q (q (ReplayFast.packedGroup 6 0x35ae2d483150e0218ac0f54d6986ea070a61acd691ad60d5c61a4cdb856207aa5eacbd52242336c38285d1227643ac1e14dfb880a1c8a5a3c72308123ee2340c6810a1118de5a386370a1137d624d889884f709ec42f4df386ba0d5c7d28fad07f23e9a66dcbd50fa6087c11b81f904b207fc18a8cdb0611364e2f684309adb3ac48bd4d598a0635626b2c1971c11357e06383ee9ab71a9c0f54c5f98be10142038f8298bf3df42048f9298ab100c6ef4c5398a637e462f83511c09314e629835d069e3152629cc5306ae37ca31cc6390c6a142269cc57f03d52f5669c8bd497fb35b45fe4221a1d6150c1104d598a0e18f269ccd39043e09f269cc237228207fc0438315043e1d7466d83069a5f18f40f54cfb85be05fa66dc2df0a91196632c866903d5336616c83c2999b17143584c71986635641a88d5a812b017c04a4c258d9e1b842e747198e32036a5a2cc25168a33341a78cd898b318ac3364c278206041c0bf4c1ba2f647a2605cf7709792f06899821a97731b44363866c976706343f444478c560d2a11bcbb9046d09e6223834484d709e41354baf89fa07125d4c2c924392e7e1ba81c4973746440bf4b858d221a5c78d4b81970234c42868d2e9703144c28c8d92967b1bec57ad0a50d552bbe73290211ebd2b861618998928f251c423482990ca20a47a44ab9825e2a26544874e956734b48e08e5e955b05c40b4814a9533065c23f4a958d921b642e94a89804a1cdc3938ae094df15cc5374a7f84920b7c12749479aca0e9c4a34a798dae1212415c82b1e6d29b66af8a6c94d314745344a758a3201ca536ce711e111fc63e787f094cb42143924a5f8d220f5a526d1dd1455291e0138c58948709042b988a4944315cc60d432389a60a62115ca21045635c41148ee0845708ac1208d3882672e9c4f585670a6a04ca0f8c1f1064528f60cb8484946f159c89984d506220872503c311140e07aa01ac05b006928be08f8018945307ac3558311061528866928e87045e391250ac5a71c2127d61de905484ef167413b8740903f059c40f49eb862603dc0bf49ad81f226360c686430219240e660809b1f3122de0c9808702fd22ce1b8868313ea0e7a3c3c78703be078467d487f85b6208a0bcc49d02f1011e023804302fd1f7e0b790ab203a16ac1ce47db882e13da391c7230fb6389c2018df48fb70fdc1fc8dfa8e471c8c71647ab80c605fa3c3ce651eba079c655477586f20ddc2bf84828ee33d6c3b5cf2906ba32a23accd511a8e0d74618419b8c26066c2f285e70b921b9e2e581ea83373f9c30940498a32066a005c00b009114ee005853a8dc7002c88446db80164652366c00b2169175e00585d68a93002c2a44699801621fa14ec00b05390d4e00583528267002c099468f80161daa32bc00b224516e600585b88ca3002c7f446438016416a2ffc00b175117b600585ec8bdf002c86c45d9801641c22b2c00b18e11446005901089af002c32144d580161f6a077c00b01dd134e00585ee89a3002c8de40c78016031a12fc00b04bd10d600587de87a3002c8814375801643d21a6c00b0cad0d2e00590b6868f002c328424d8016425a102c00b209902f600580bc83d7002c371417f801605fa0bec2bf0d1e07ac66d41798dce1a620b9c2c506c905ae0058049068d05362e083548253102412640ed876a240a01ad079004e47f2005c00b01da0afc0a6812909a213540b5842108c243ec32f80d1006a28520b5c0ed057e053409486cd09a21b6c0b58511083e22dc58a866d206243ea0b5c00b029a04a40be84d102d6135c0b9842307a20dd451e87870699002e07682bf029a04a40bc816b0016108c086400b840a03b400581e300420afc36684d109aa1b6c230863f0cda43ec1ba9031135a14740cf874d0fea1dc4163829f0016147407682bf21f6053409484d109a612ec25e868b01be17fc2ec8299131908160b988b301a215944f5803514fd05ce07682bf21f5002e07682bf02f205ac53c8a21153205cc005837520622e020b9c54701a200d453640ed81da28bc0b98aef1736002c2888af506ae28820b9c0ed144205cc0058375155905ce1928b8481db28bc0768173040a0424192814d0252134426a835d06a2118400583f50842102c1ba89ad17822ae405a824c840b19ac4f54173945e05cc1a58b9b02122aca0b9c0ed145e053409484d109a605cc1fa8421083e102c53f8baf17663efc5cf90790eb202d43a684350fea08120b9c0d1029a04a4268816b02e6134c25d84bd0d16049c0a482ef219a0c143ba87ab14fe09045d747ab80422e6c45b800b0a2628943a787370f56090454a8a9115111eae605905f184d1dd60a684d1167a24a2076ca2f029a04a450a802701da28dc5cd841f00161dd42898a4314be41e412087ab0e8e1d3c3a58a4714371e4c39387ed14e903b650d8a1501da428c3c88751245608cc5144a1b945e042450d40ed829a04a420483ff14ca03b45264b8586ba2bba5c0caef155b0d4457a4a2f82d605e45178a7981a20432517ca2f155a29e41ba9031170a0d445c04a79806a29e2851d0d514bd35be282861897b3107c0d54b9b829a04a420f84d109aa19ac23049ad94ca2ecc1a88bd88acb05340948421135904ae3c987af02550df601081e307ad0d5611a81df22f10b4e29c8564840f0b4c103427184e2) (ReplayFast.packedGroup 6 0x1b9a3aec75d21ea3e340c98d1b123e39c434050f58eba3e340ff475da1ea1d7441e48ef91de24323aec75d221219542ad85551c8e39c41a551098dfa3e34881c5cf1adb168c2d28d6ca1eb247c7388b4b116e43d287dcb51132943de180821c940f03240bf475da09e281c41e90f5225a1d7480650f5a1ea411405483a11f1a413c636824f05de3ee2503cb4b1ce2247c45b904f049e43d47238e710152172c8278655140e175c1858adb0106244412450f59f1a43660be88e0a1731c0433650b7810608727dccb5111cd3e367c683bf877e02a27c6cfb91329392e7c680131c953ee67dc824f209d42d62f68a989f730bbc15f80a907422d427d8c66b059d09364cc89910c42093275bc063043932266448ca51d6e073472f4b479f722d1c7d88722915f13643818497093222ba855c1df1d49428e2e281ea984b06b48894c1b8ac21bf461291df228a306c21a8eb0a12f44340f546378c6e07aa838cedb0699416e3809144a09f02ac4904fe79fce24b271bc23d0326011c45b81c098db072c7288c6d03a638da641ceb912711e962d481be83971e940e581df03ba320a826c2c512850dde03283769ae3011c0e04c899ae232240e48c7894f329e44a4502b85ba16e2810c471097524c617e8b50834b24c40d28916a02317bc8fd4fe9858a266249ac2f312693f9e17e888a9f4f19f47624fa58da61ac2673cce712ad0c76379831c9f330a2449f4f81a1720c3a1bac2a306e93dde17589289af314ec5fc4a799af224e2451c17114f1225e17d88a285e30bc417c88969ebb1a1c08f48b5853222d20bec17d239538d62f7861299f332941ab8f32861b00b467f411f890a121c20583ee80d301a48c8811f0619335e188817e89af205c64d40ab89ae02ac2e84c299d621ab245dc48b117519d627e85050c25084e2c08216831f0d944ca40ab89ae087c33a8c8d10ba02ac38090b10ba6064c71a40ab843e135c42e8c8d042630a484680870dfa02ac0c7830e985344cc69f911e89af323442e8cf909ae30a4380821f2242173c2d18cd7222933e66468c2909ae1c042e485110ab6155418985810a12134c88a4c29991a30a467c4f0f8a4a0cba67cc4d70e02087c2e785a319f130a610984d70e02451410f885d18522f7c7874c29a26e022c6144f0f8b92175a722c28911f109e6005827902fd389e713821897bf08845388b6704822b8a429c2f923f120ae110882b10ce214c1a88bde9a4314d431e44d78426087c738891f169621746468f0f0a0613fc283857d22661f1c72291df0dfa2b6c26b8309010e070416d82bd17d60b3c6908a6c9e1f323410f8cf89dc30894513835d16c53a1e78b8c9906ae3c3a6d9cc6906b639526d5c3511e1d364e2a1886c978731a472b83511ca92de67878c9906a23c32109c21310b92da67308e57069e3952588c2211656089c571422d844208b242ec2210462394c6a282411e31084e10985611785214e11088528427084c64643d1805a3662109d16f042509364cc889916d22652109c193043e30a47389167169634fc34c8b7b0a0613fc28382db042621747224213a2ce02a448f8b4b1ce2087c10985cb059207ac1e8824c83df14640f749f58c720ae24aec63922c9236e0ba859504cd21960318b788747207c133427ba1fa41042c24221844209ea135c4510c7a17bc6c9423788b642ea119c10903e908861108233162108868b782208447018c10d42218466088411b821f12ba1c044fa845f11b609ac1d188650b92088c6148e710bad257611982212266064c10f895d014935c60ef81d31c792ff60e98db29473443c8ec48718a36147c4388eae8c2b148434f865084fb14842f786148467459c042827d0112088481890e90466413a13ed167010e09f4110821f22d20b3453d895d9a7e088a340c1f50b0b14e42b2427d8326088411b821f0ac2155c13e916701522d2c48f8e71010e020c2e582130592088c61482190d3207ac28382db0c7a0f46084844108a2033c85d803323b5084e05483bf0b96064c056855722ce2e2c04180851ce22d2c2ae856122d245cc07084610cae0c3c18381f50b8a084c1e8424d8a1218f421a8309062207ac1268680842728e431d81c5042644ea11ac6d10b0908ce5fe835104662ff41a8895d046a35c265ccf8119720d447c44cfb99f61a62614c581185116162c2863897eb1a1c5fa4d258dfa173a11dcc370a21088611d82211b5530a61708216979b17b41f74b4d821604240a5423b84762b6c5e6818f015a088410f82231a7e140c5c58c2890bb087c0fc81ff0592349211dcbcd044208dc10f85d11c8a2d342d1885d0432003c009832f0e8608ea738c16902f60292722c5cf0dfa0c3a5fcc00b069118662f7861909fa18f2119c23317f12f361108bcc9c5b063c0a54e2789fe0cba704c3750ac9356e3508d5a9a4b2e3448f8adb031e34fc281856497ab144c81542219a4a2f544128bd5044130de36882dd057130d602181c2847708ec149cc35186e0d741494cd980160d125eacd2522421bf43648237043e2f5407b830f06120b6c70486cc89831314260840b0c4d2f565ea8d252242389c38285d1185240a466c4c29953a30a48274e279a4a448437e8237043e021c56d830e9a4b2f545884c2984760d5c61482351a4908ee119823b153a48fc8274e118df61442704c2590579)) (q (ReplayFast.packedGroup 6 0x25fa0b5c1f502d513064cc82c3130105ae11f821f0b6e44cc59b88350982072c0b5868b06022b44885883d11a632e45c18c71210e2a02476c42923f5234e46982d921cd234e05588ed11a62d02476c249043a3adc46fc05f184d05ae260883522d608fc055830b02d6237c104882491bf072c46f8fd7221505ae18881070a6e29fc613838d02d513068b5881f20a647c441a9133047e17242e58547015613041808249043a005c2dc910b11d92d1e65a85fc898345ac0e5881f20a620d417783a10156130446f81cb2082065447388d30511237e41e88de898320d48b5830b23e217242e5827d0396207c82990fd166e02ac29b8bcf021a06545a38b230686118400a838509823d748d64b4788a2313421f8b47107a2b0c05648df91a621a241ac24f047d1c8e7928ca506a23cca11fd16b0b96151c0559187031a1c8c06f80e3223e072c0fa8b37108608fc189910b189a206c56886d1023235e45a28868847f20f47848e511332230446f8835047e470a391d187031a02ac87e881f23e241045d990bf03ea20f43918868a30f24848de8307230e470469c910aa38307d441e51bd90ba072c0fa88c0a34335241a88c30a14b42943565195888a0e7a8c3c1f5039629b4461517b80be0062666c6fd199945ae05581cb03ea45ec41e916a8c7318e440d517b952a206a8b5cd5d106d1eae02f87aaa10b1d547cc404989e2421402443d387a61d2a060c0c10b7138e65fa91b10c4d381e1a183450a0648e265bce391c0e32da8b4c4030d222ba20acc88310ee21cc437887902b221ea8a2c97f130e26444c98159133523b60e5824f106e23f48e488eca28317148444aaf80f62aba736c4211cd935b60558cd199a2173a077cd6d01dd44261fa83ef1585434e34f86da85cb0b9488442e985d212ea6f1c2eb11953766444806b106d12fe21184be992f3c6c78c86911e292ba657490d298bf3bec8a08c9698ab317c6ec8c551bc545061ad8f009eff0bac4264e399efe38e465742d780520b5a89dc57505ad44b6030837aa24b19f4183490fa3760cec78e49098846131241dc4c509050c86463890f121220ec190890095d341bc8d541a18a322ba40d051238bda0faa736c5ef06b107a62d48e6c83bb07740f48c74a23f16a43af5113801a0d22532c51914ca06727c8cf91067d14c6298819c8c0f005430349598a9e2562888cc310036328a884c5810d1135c61ba8d708eaf150c3ab50fba3420e7a87ac3c71051435e05583c2a17f14dc5fc50b790ba34e41834e499c9234ac1178ea098db0e740ebc09122b5074672d8ca103c63c020e5c1d718da072c0e84d5da1ae35747804c0189aa14223abcc4d06861d5c29f82ba917716cc04982688c7b14e4600453b83d614ec31e46078026049402342b78c720ada300cca918d2090461844f38c0e13cc30044c7a2b6005426340c5818a0a6a24bc493092e22ea0ddc63103752e8e4068ba28377436c0dd504fa09e0d220ddc1bb0695413e862853aa04700f41cd4aef82da2bba80bc145027e05fa65ac69f09a92d1e1c188e2846b1b6411a4a0789fa4492062c0c5140d1c8e4279053108519b65a38723080e32d22a2c6dd0d9e19b20ddc1bb0a89335e7e682489757370c1fb8dca8fcb1f942838baa92cf0bf414440c98192031466b829691f7259c47d854d11f9391e2bd837a9a73323416d885c976b1bec3364641976a1904723457b8af634e21d7c8fb075e23e21d4c21f0751181620386049f6b11bc1f64f8d8812263a425c60d06950eae1d5884a92f725ec8d84941805e2502320cbb50c8210148034e9ba17e46da23ac47503d5085610a8c8c9bbb43ac87086b49a0f00bc74d497ba36e41224a5c97b1bb90c36014830c9283009c0158d06907337242038f4a876b25048c3893e875725241da894a875346c464640ed90720eac41c83a901d93a6e0148d1c9cdb039c8d34e479f7a101c7db4e37844234ea577c1650291205640a8aee955f0be45574643831a190a430c22110c116262c4892085e30bc49124277876609da324c6f30c9137ee3779022990313fc64047bf874a1efa143c221050d22ce2d588b2916f0c5445b4bf184422fc26fbc46f082613fc1bd80170a020fc21bac1a306e92b762008adc8bff0c542ff48a5848222926edc40f240523660598e4e91270884490475d912623e21dfcdf711a509ce72a8f290482351a136c2211b3237441208d00815b09b441d827311b102ae1df875d015644540564c6b874243ea5c5c5c90b9645b2126d173233102b648f875d06262d2c45b824d015602b482791df1dca459415e8e370a06459c041891f1d3602a41d082ef057e43ea126c0ab015a1d74189904f0a8e02a448f8b4b074244cc51c84fd0492093c71b9167116e442c07f8083043a0bfc15f824c947328e42b34b459fd22382055c0ab0e024514056875d0626247c71b8ba6877b09247eb821c8157413c7eb8e4723be02a41de875d01ee02b4189904f015616dc6fd856d0a0613fc283891f22ce38dc5c58ddb17d600441978c6b052622945a24e47815a413c8998fd71bf7064c12491671a3642da65ac3fb1bf63ed2612ca2b048d2bae65a81df1cd91b9e00981c0815b1d741648aeb0eba064c0528083059203dc086808501c202a40568c25062611848358c4d0c762e842a18b15202e43e40ff86871c8e) (ReplayFast.packedGroup 6 0x381405581c11ade24644864891868a0cb4904832b002213f427f8e97179a070469f8beb191a2242102c193014a021c73880a9015624b469f825d0a0613fc2838581040a07fc1648d8d08aa13a4697492d991a2482486ceb91389242e897892c920f1a8c34e916c9203241c486890b0f7e2402438c8711f7d3f2630c81ea852b0a5414c49c5938a27644e987bf13b5377e7be918d1bbd28be08180bd184e28bc34c4eeb83460a8c82090fd0ac93ab635591250d6511f623e837a9adf13f46b74e85a27a434a08ec67b02392526144894891170be4494888b08d526364c6844a9cf331d48314dff8dae1aaa6facbeb11c125d64ba8b1c99e71b3c8d14ae7933637d44ca4959963633ca45dcb2318ea2ea217cc2f91fcd02be14480ae852b37fc14a42a7854e2b9a094c0b502510a9e153895884d30a3413488bb1dd509c6738891f19b1032e06582709c0b116c6c6c19318df02ac63780a884e3019423d8270999f039416a841f0e890b56213810c8457218416a83570455321688f8cce935f143c75585151d5925b64b68275135d143e289850f0a1a3aba5e4c1ef1cc6143473042078aea081a01ac0351b191a0e8ee90e104361a0c23f40359d4a401401a8fe091933f5c5e483bc91232b9c4648890965f15345974c6f9cf2029248cc0ab1231181628a860491233f447e48e0521a23a12447c88f11212c4608b901d1ab2391a473c175019e28ea40bd13911cd06960d288ca86cb0d9443e44d789ae205c63781c91909225e5888b42864706b416c42f985f2225a14ac2950645047e25d84791a1210fc08f4fc588060fdc7a94c3586ca24a2131d0f1186a098a0e7c925039e2302424c07b0102212273ecd8d187e079c6964cf396a224a2672cb5112912bae7e2885e93f30fec7bd41dd8992133426789f883a307440ee8aea999f42ac679462b8936220a1a9ceb10c560d4a246c48d10f90276672809d234d32fe6678cbe9cd33d341fe8f58999f02646b14c29a28a263a04ac259012926fe6288def03ce36724a7ce7d199d09ce17b89be844f08841394207844e081a247c48f1cd123b632f88ec921f412448748b98d8e22e201ac241006909762be825c84d71b241354069802601a230cc6c90c311856352861484f747c413d419b8a42066a45cc6d32055125e37d8c28885f10bc24b88b89123255c4a78495112128f651e850121dd46f6208902e9b2334446c884011b0943261758916911724b4445849b1251027604f809d187d3e0e80c8f82a047408c45d50b580d6248212ec25d1a7d1876568861d01ee1b320b9c999118205cc49449bb862a26ea663c99b05ea261a4c6c6c9131906de66390c8809b06dc026505d932e0a1442f4e699cd227c26b3c46510f512d6849832b096a0542451c505114642d2481c9031acd387e82383990b5e0d2227dc4fb1e852b2e70f840707f2385a443d0290d6a2b2a41cc8391e8922161cd8bed20b90e9644383a5110937166258dcf06ae37128d6ce1f1fd6100470c421184220c2a8d3cca50136353a8c3cf4d1b9a10047ac4e1f9c3e3fc41fd8ff2947b13dc08d8a3ca2d706bc8d3513599423cbc1ab8f468e0f13a43834ff59fea0e7a833c2ad05ba07aa7d7cf851b923d0c1ff8f209f2f397c38d8f249f0b3c8438d8e5a852b0c4414a4dd5841609826d1cf391f5e32aa66cc59f19b1259613a89649307188c4c14cc19f2a3e5c1a88cc0903343ac40c4c75a0ce023c049834497cf3e147aa48199032150c27e8be683a7074c0e48c7490af215c51547878f0e3ab46d18c7e97fb0e0c5fe8dd484c3445c130511da23a373288fc1ed03c231e2672cf451afa026467250af89c619b2133d0af04cd447662e80991a21421e7918f2b07f23c9223ac4e508e91e9e16c87a70789418e875803d0d693e8e79a83fb1f452dde5bb89a697532ea40fc4b9f83f20b245cf505d87320e5c0488e76a09b02646994a3da1de13dc2828a3ca05f10fc7634fc196a2269240cd0eb0a8620647e082609f7b05bc0b381489923324472d8f4703ce32827dbd11704c93ece72f8f5503ce32927d6d1db22cd3b56188898a95972fb40de81bf00860e7a51dc08d1475235e76a82ce8b3716742cd88d681bb167406e4981959626046bc84730d1d3cce08491988287050c09e817e85cf05fc17380c49cf719ec89a4e3f9c7e3ccc73d4e838bda43ba73ed05d1cf92226444849d11fd39ee73d8e829cfb3ecc1fc8fbc9c7f3aa488e8e7c999f401c7db83fd1ff1331e71f8cc707f2333a7aec18d1eb922f608d8480917322f424888b89ebb05448718ad09e67100c1fb8ea2931b1b4436c86dd0c6d03260648298837306e44c64eb7a09a23024c6c0f7131939be80b84c499cf04ec87e416b99ce05ac380845f1ad92f4e5e98e6f1f5a0d5c7de4ce782d615840e588e0996b15cc0d04c71868a32da0b5c16b03b207ec47049bb81be038c09e9117184d23be4dd88ee930305bc0bd8d7892f320dc457c3b111f10bee17d8ce6906b21f403588aa85f70bec17c88bc8eeb22bc83189f0847f05fc5e680610ee905ae0b581f5168905ae8b5816b047e25e422a83b9067e116c41a83050c2e0a2c65d4979a2d605ac4bc80e508c231341d0883505de072c0fa902e92f305ac0c6823f22d6172405590fd103e47c48298bb31cfe052c85f91e7073e28ac12448d392f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a043a7874b0e4e1fb40a68f6714de291a0a6cf6d00963aec6ab82531dbe483c824803d10ae3d941c48123029a3d8c1a88cac829b012c75d8e6703922a043a7871f16fa05347b58cad155615247b0414d86ae32b2025ccad00963dac66a8f671eda399c0258f6b1dee0884293874b0fda2ca2025ccad1aae3bdc1108e67004e077c025874f0331012e77b8d57195a026473381df0e3e012c7b280390f79012e3d687271dee355c65680991cce08842a1837f00963da47b68ebf154217040a6874b076e15c43f684f105fa164a025c04b1ec63bdc6ab8cad1cce29dc7b387c51ed9012e77b8d57195a026473381df0442300c3a7872719b60d6c7b483511eca012c4ba4cdb9aae399c5238f6699ab0d741ab835f1ec63d9453b8f68985b18c45da4aab81322aac8188dd6980311bc01e4003a0b2000a5c2c6fd109d03fe16791c5104603fa4b8c6c911ad1b6e290865f084225c41ac415383d61b6c14781528abf016c518918b22fd156637d85590abe42924dec6c91a6925c6351869d0bde300233bcabb1d8912de43b83b113ad043e37f810f0cee12dc32f860d0c121f1a25bc10f096e1bfc355867712573b6c77245318b76150c0b543618a3214c2134c011002a46d2101c523221d076675b89231332211461f8c2c821f07648ac83a109d61bfc25b8cd5077605440a5906902de05c408b811b021e0c948418529220a1aac7239137073e0ccc10190eb156a32344cc892b06c2244a101c45908a60646195832d09fa444a087c1d9096e4564275814b022a046c08b817102de043c0a882ef20d2064466a83bb0dfe19dc22c84531d0a0fb48828b850cda391c1348203127119de22d81d9096e054483486ff1f52248433b8c8c84071aac336866f13b226f44b8820310ed09a613486b485a7148c169467783b2456427584b7060a33620fdc6ab03f619e433b89c299b321940a54cd5a2b2334e01a83c49773107487c86770d5525968438fc51cd11ac651d8c2683b3344c084845f03b107ee5dc86aa83b31bfc25b81d903f61acc5178cf3085240420fdc1d9207e04ec22a81fb0d620a3441589208d6305ac0fa856883f7037c071845b22b213ac37f84b712aa05ac53d83871bfe25920ecc6b10276456481f84eb01c6115406f81d9051a2554115892083b305ac0fd81d911f62a7446146b18dfe12dc3588cf30cf2259464ac22d1241257e013921112bd31c60138021186131be89b825d03d5288e511918b244530fe422805111812f2e0ba90fa975f08b4098888c973f14840f585c51c692e367b88f731eea48cc7b74b858d6644dc8404b4b806a3352597cb37225104060808aee83a7074c850484b83460a8c42543c1a1ae0f0256dc285165e393238cc5dd01661c62186c6170d3e3f2213ac9410619092e13a824b2151200613a90a9100244fa565cefb0e36394253ccefb1ca23c1478584030e3528be3658fa4938b17241a39010934f02ac41b49938156334a4bac537179525b62028b7492bf009c0ce48dfa05a257a00cc0e301be00648c888de92cb040c07180df031a257c009805f0c8628ba4afc21b0432445c3664955971a011c8bd8c2692a7138c86b8d948337197c0cd494f9de632540f38e4e91cf05bc473494b99d6006c61f491f9b32373c480c1e7189523be68e8c3103ce35420dbc1b71be6253a475cb5112a9232616c85b319b51de656591ac86c316742a687410ef20d822ddd07d089a16ea45bcaef0d322bbc26848919e620d5c7a7473389c63ae2221c4431abd1a5634a8b851ebd14367ab86931eb10b9626982e503d50936639893e83271434399408591da197c60c40838cbe0e1a01ace71006a2b6c041808522e600d456d8083010a247c12680a91696064c71642e99b020ba22cfcb1b1869064e01a8193015604fc2cf8d9491131b2c36986ac8eaf29e4242c953127d074e0e98e14890305bc7d5914288fb14644af8a80870f30648fd40a7836e078c71f4035806a02a2044c5fb11d5021e41e87570c3d00d604480a7010e00d40c99041207e36341dd8757015615a48b78974814f36341dd8455006a02ac04385691c0a064c5a5810d207e029a138c56911ea23bc4a58f06819f0e1c0674205873e033e032847d22d9029e410883d18e100d604480ab006a420c0438569020a064c68d8c6f08aa09c44ba4035832631bc22a80a7014a02a427480ab1b2a020c7388105123e22dc0438569040a38141278249122235c43558beb209202ac2b4809711f600d4444894b1201021e043808983262242043c0a90156022410281ff22ce064c702816f02f6020c0438175021a033c53d8de108aa306487791fb19b23c9c27484e3049e092424089110d560a2c6d1896d12ca264c80a8990819f11840ff868114f60ef48354089815204248b38089010e0214041817b02ea05bc10289a708aa13a427182c91c0a02ac4e280331f5a093c12488c9122241240678485173e30641f549c5a1760cac5d781f8934f459c04489c492cb25944d34d2f9a7e32324e2c0ab07810336066906a8d031a040ff4919815615a2486c66d131d08160c982051123117c6374205832602940448085169602ac10285691b1a11541a28891021a40fc48c8b1c9123363422a80a909c613a405582050ad204240558e05032602947388085010e02244488df5032602940448087010a) (ReplayFast.packedGroup 6 0x22c4607473da19a2ab2374c22516c62c1c5668221161d12760c090750fce49042f19223093a1ba4880873d23c1241e21f833e88f3138c2108953071611e4230865f0cba173c5a544798842138c3de843f12a60e2c222847918160e34841803507962ecc36b921f1a121aa4799816a88f3241c23c49a78d3a1a8c1ba464f887e296a20cc4190c9d00fe059803e84fb172c2e4827c80db0264036483f934e20fa594c6fd0795294e121857300b642f48c58a52964b09fc4394af18622094c5a14ab3825a2d0a45bcfbd116d247e8d886990426387455981ea920300d44cc845f0e2d078e625891f038e24046e78d991b62078c887866b1b7d247e291891e920324046cc47e59bee104c198800f00221f92103c519040d01860308a3b06f117ce36c85f28a9f14642a740ef82f603ba278c16f09e12b7628b907685cf1b5c1734a478dfe291a559c6d9179509d619282749557096c72540958086025245cc6d7117109ae22e826a80d3003c03444c7843e42da189c4c7208906ee18981ba95431a945a346198cbe39b22f9c6dd0c310b9e2f982e68c5b14143164a9b8a6e3e42537c0351061291e33d8e0a94431bf46b647c79dca1bf4355860b0f8d286e1e085d080af1e4402b87511c9e3bd403f8d40941b085c10d88db0f552826018841b224d26de055871c930f376446149699b2225a403883fb1b1525a61fc84071a1d25561fc8c5a921f337c4878daf07f63a8a487c3f9080e369a474cf151e1a394c68c8f1a91a3396c5ba8f2083cb3be478b81e51ca51cae0c691b48cb715cc81e865b0f260ecc836418987621cac0c448b593e60b0c4db4897849e43dc1244857876621da1cbc5af072e14dc2e885af233e0e6c54247c5831a333a3dec38512a51eb622d87168f2f427c541454f80b62a0451085730482257c24a847c88cf144c3d087930ea21fac233854f20ed01c66318dd31a2e026400e82211c6636bc0ef8ebf0e9e1c7c3938b2500e11d9e69e8797073e1b44504469592963fe41ab8fc68cd310fc6c246598e0a3312329c16f203a387a31cc151175d18b63198d648c132a8c1ff8b568c07088444b4593927e0ec442345719e4a2dd472f450d82de059c0a544d182a22232221c5e908850f0e46882b5992e1a5428640fd81fa0ad21dfc3bf1f063e4a1dfc3bf1f1e0ff47be43bfa0320fe47bd4235846a459217fc2ff0546068c18a8035046620ca1cacb890d9e1b5c3578ed485ff1b8436785cf0546068c818810902d50bb68a6917d22ad0ba61108ab31a9e09047ab4299877e02ac47441b58a1206d431c429596ca14842f4910c81eb44e44ca40ef80be31ba057c05b153500b608c831108be115c22e802d01be038c6139117147602bc0a382e9121e3b1c31384bb0df643942b8801900862e9c14a40af88be00d401680df02320c4461380e314761c741e1911708ba3c9c084818d01de406c1778303015e2e9c4aa8da5210902be057870102d6164c2b240af8e3a0f0c55a80af1e9103be0c682ff21c500b622f8035005a0f2c1e08db508ba00b422f803507961c04077816b210642ec8c040efa1e603d422f802d006a0f2c0c6845d208203bc7759099038503be38085550c5a44640778b04805b117422b845f031a170426882ed073200b46c084bb1c72032663a91b6805b1344064802d0d9619a440f839c805b117422f8399031a170426880c90c0612ec22b82ed0c4e22cc016811906220e5414c82cb20810e5628085eb09a631641ca8548853311742e080c9005a0a64008832d11260d8a301c11906060522064c39908ba115c22f81190622063406484bb0df619f46bc40c989a2115c08c818d06222fe4282828d174e117c22e85c105da1a1c50680c88733063430442ed82320c447638d8105da09a41f683ef0d0e2fd48ab850517f225ea176cec70622408425d846f05da0e6c1cc8bf90016140c69f8e1e87330e5c12e839889a3117422b845f031a134476386090c060ba2304c1190295180e01685c109a2180c0ba845708ba3b1c6c0845f02320c440c6902105da2dec304460388ae117408c8311031a09e432c8d5e89a3117c2e0802d08ba04640c6860309a227ac07981490622046413c83030ca612ec3438627209222d432cc5010656187a329c11921ba187a301c119031a052c301830302ea117c22e831109761a1c31380611d12182632c90f28c0704648cc45c1831a39fa016c18d1cfe117485d8119031a0c4422b90bf0cbe117c16880350c7e17048db871d112637247a58f210a361024016805715ba3bbc7638f428b83199422e90bb031a197c335845f024e09ec44980350b821c7482a87168b8337247a58f211cb625a453490591761164e58291188ae31c041888fa70d3a18243068653212d13c60b6817119f50ede68f8c3303be350a172c581179e0d2c0cb82e513e90bce37982c504fe1d9a129c89905e6261a0cfc1e301ad06662908af0829b1044877409f8ad2443c0b5404b8a3a00840f1819e807f3bdc0258ebb195a00fc7b4809f1cce08843018f6c807f3bdc0258ebb1cce08840e48f6d0a3200fc3a38bf118263d8c81f8dd6807f06647b3814d1cce3db40258ebb0392410c3a9803f1eca483c76f87e71aad06666ab8f6d1cce14640258ebb039208840138a810e8e1d3c50d874a829b399c7b6851900963aec0e482211aae)) (q (ReplayFast.packedGroup 6 0x2ac83d86fd0d8e0bfc162827f11061cbc41680b9164a12a48e8908b0912123408d914e818f0bfc0558e37017a039c31f8b45015620dc37e88ff0d8e34dc05c88f105ea22bc7dc40bda38e0bfc073863f11c202f438285a90b9e08dc899912b21ce20f42db8221018e32e45c181df195e32cc0178cb4818f039c31f82cf017b016417f80ab1c6e098c38285a90b9e439c073863f166e423447081d505a22d141278281002240cc15b819508b6404405e905301fe05bc845895302122d345fe830b148e0faa05ec059012a031c05e82d7a15e263a15bc0590442072c04f8b83012a14840ef8cbb195e13ac58780bd189d0a0602c82ff01ce18fc0ea82d10e0a16a42e78b45226644ac873908d0156238471b85b703d216e41408ba105ae148c88782b685af039c31f8b3704420edc019809f19722e0c29081df196632bc4a9814d0ae60efc16b428180b20bfc2d4870503aa0b442dc80ab1c6e07a4073863f0b9e236c51c8523021200ca131c0ab049238da0eac8e101560bfc71b8b2504120922089c63f1689039e17f81d5050200d443580e705ca117c1e090b081cf12640738035106e0754140886b0aaa156c17f85a91c6e098c100820d041235ac478819705ea23dc08987770fba117c8eb88f881cf12640ea8281006a21ac2aa855b05fe16a471b847d04fe039c131886f0402083410482c11ad621cc0cb82f510f6044c3b9877b129a41ec22d845702b1039e0ea82810cd600d413f886b0502075417f85a90ab615543808511032e126407382e521d2127422e805910ea21e419a887b0e020bfc2d48877224612441e78fc712a642c224ec44f01990b9602c855b0aaa1c042d48511032e18c487590630cd60b9224cc03508fa220c13f88fe88fb00d414081d505fe38dc43585a90ab6155476d8d6b1c220834131428191fa075448c847c83ab075447e828108fb09fc440428183aa23f4055828113e5075601a886b03aa0bfa236ce7907810e9e01a886a872b016437e90a30b9d04c642e813109a10db602c857d21a50c5649289290932122c446893d124d0c468b284c085e71aac33d8bb885ab0e1470342a582920e7a151ca2b1fe9091e7ae80e8848b091c116894680a7169c8db8c6c800b34146288d9d1be2001475f8dc0800b1d3c3938df1048a37ac6ce824120fe0014013809b0e3e014c1518d9c848b367412282a383be3702122c2451bca0a8c6f78523054a1d6c6f642a5848a37941518def0e961fb43a787cf1be2367412080350a9e37a485d83f5054a16dc1e584d905aa01c43488715093e2f8c6dd42d5848a420c6f242a58e961fb46f882451bca1c94841807085473144151835f1bd50a8e6f882a30a8e26fc6ce8df1054a37a42b988a51a090a9662882451bca29dc1ab8de6854716fc6e0424598a23674122835d1bdd0a667d38bc0848b3704449821f1b82091c1ad81df1bd609141a88de6848b0164601874b0fda00d46f8920f0e3637a41fa8add146216dc3458a49033637b42018070844b00d44234217874e0ecc4fb41c98b4e2a6c8af41a9850a25420d3c55105e505ee22d89d882ef009c28c8a2282e314642898f5a81a7071c0698bea82d316a4596414993260f2a052ca010a02272203ac05b0e1d016602c8075014a42ea03ac03500ea1b843678315034e0a8c0d181f8814b016401a8075062a107c212922108b62a14052807504421b5c37086cf02e21b748448b4d14520e54127888e814b01640bb816905aa00d403a86e10d9e0c5405288330b9e0a9402c40a580b20a940ff4075943a02940a4863f00ea2d0410b8b6b162e0a8c0d186dd044905262a38075042e192c409878502920bbc18e414997be29c40e4816902e205241278298814b01d45a0821716d602943308998814b0a8c5b1852f15c6144c0e48aa300ea2d0410b8b6b162e2cfc015908f0e921c342a987470ea602cc0d1817b02d2198c51381f9014a29c401b81a910820f642b5422583f2235a10bcae303922a8c28e8a1d042e2cfc9008b57016a089210bc1c9154602cc10b422588022c4a10bc2a3144e00dc57181c91546287453487470a3a00ac188831514e22f7c84a8b4f14560f6459541c9a07e016203ac07516c61f5c818805880eb01643eb90350a8e0afc5b585451661016603a80590a8e3b8203ac035062a1b8436780590a8e01d20d3c5cf106501d62e78a8480b3069c02c824f0391016602c81a7044a0c4418a8b43165628ac5a78075042e2d9c538856d0a2e091214cc36d111909161218a1d15c6257c17e847c80eb0c541888a2b169e089410f8a710052016c578812700ea1c9c3a78225143a0a6202cc201034e089450e8603048a11b45718a71180601643a7872722fe049c578446d85460c5448a436d95662a8a0d3c1a7062a0bfe01a8aea839300d418a8da4834f069c0e48aa3044a2b8c5ef8b0f245222c45b583f50c1228b45ae429998062b8a0d3c2ff16ce089417f8ae30a3e2874538802917be06743a587ed0e9e1e3c3a3879301a20c4418a90d507ea069c5958a2b169e257c2a78a3100b611b42b9836d024e2d743458b5308c62b920d3c51f005206743a7878f21aa1d2c3f687270e8e410c0d3849d0bc5072615181a3062a2d8c0e48a1d021207dc14c41c9854608945b18b0703922b3411081a306220c543748c21053207dc39e830b0d52) (ReplayFast.packedGroup 6 0x138c4a9852d0549016602c8a0c8afb016448f427d80b209f2221c059088515ee02c87aa861b0164186415380b2054a2b8c0590db515be02c8b9e8acb016445b419b80b2066a2acc0591191006602c80188aab01644e2455380b21a022a4c05920cd151602c8b108a7701644c0452f80b23a0a23ac05908e9147e02c8e6e828701640a140c180b20302288c0592245138602c901089ab016455044d380b2186211fc059047d134602c8d7089530164827449d80b214ea24dc0591799031602c80c48933016485f449780b2181a249c0591c8d124602c901688fb01646af446d80b215ea223c05920e110d602c8636885f016471a427980b209e21e7c0591ab50ede02c8614875701645fc426b80b209aa1d3c0590b090e5602c8c2686eb0164704435580b235a21a6c05917650d2e02c8446808f0164023400b80b2002a1a3c0590dc50cd602c8548863f016434c429d80b20a7218cc0590d1d0c5e02c85b88627016432842ff80b217b217ac0590bdd0b9e02c85d885cb01642b242dd80b21fa2169c05909a9010602c8040858f016426942b780b210d214dc05906990a0602c834a84a701641a341eb80b207aa0bfc05902fd091602c86fd0cf6135211dc48f13a908b62178a050926280c24d89fe84273cd42b8420991f621820f2c0590f5608720ddcc731195035e165822d03fe079411d8209006a2e9c06b82cb0c6208b45da860d222a17ac22b828d0376117c22e86fb04263ac442581c10b5600341e483311675084e1ba89a70cfa084c58586388477035c165822d0df6440a116c05901ae07945d386310a7208b476d8435092d08b65d380d708ba079488a8209047608b44c4865f00b2208c37d855911120b4c060838284771bec33e85110cbe2222116c1e5041200d422f87172365035e11d865f047644541168b0b0bd6079411c8823059611745828b931416224c06b423b845a08e411d822d03ca08e41658631053e18fc12281c712c6082477c8f1b1ca63264163876f009509165d3822d08ae0a340f28239048a08241698b78848b016401a9115174e08b433281e50472117c16586310ab609145688db7221a207c18985d70b020992122c05909a6224c56385a70b920914788423b974e07941658631047508b612981e5005a0be45d382cb0c6208b411dd0b9041208ea116c1e5005a0be488a8291174e08b44e18db705a6082422b8f0d19320a346d5422d80b20794016845f0d0a175c449857d045a222a129d1150522186c29081e5005a0be45d388930477115c1468e8683cb079407b8ba7222a0b6c8128ac70e620c240c682e71c21079611d91150bd6079432e90830cbe117c07b82cb006a30dc288889302922cea0f2c309060e0a6c56886a903c908ee11d82cb185a0c3c016830884772e9c22b828d08ba117c07b9115059600d433290bb04a60a0402c823b01810a06449814910d9094e22e90bb0cca445422b8ec708be00d4129889302920e0c4d28925213a1d52129c059222a18c428882dd06120c1c2dc8d5b03cb063413441b190a606c206bcf13000a3c340f280d71ca5082601a884f164e2ad20eac3ab129106c649a888c835b016406f80e3027a1ac209cc0590bad03fe4db89cc81cf198459740bd806a2e1a05cc2211242075468981ad02720bfc07f80b9104a082416c82bf0156331c05e86e50e0a26540c5894d0f061f7438e84e0817b016417f80ff0b5202e441280e720a606c41048cc702ea241464082d9057e02f42e98c6b04a6116c32c855721ce142432b84e3114630a205cc2ff01fe02f40f980b9224109fe83183c0817302f40f980b9057e03fc3828995041e2d4205cc0bd03e60bfc07f81d5198e3b9405c40e7801e039a0eac03503aa4172131ca071515094e2ae865883ab0bfc0ea870504c6082487583c10272075412985d084c7075437e900c84a71bf405e82ff03e63f3441241d5817a04e40d6826305fe09fc2a381f3104a0824129899903aa217a13fd12105fd098e05e909905fd06c609c82cd017906b605e82c9027302f417f80ff03fe07d42b081af04c604e413f90f1041606b40c68fbb22e61f5481687c5006506b617f80ff017a07fc13181390aba07d413f81b1035a0a0487e856108c20adc2d4881d20190ade2d488dd1bfa11b2140c0ff017a07fc17f81f5035e098c13f81ad21e2082c09c856101c2118213fc259049106b609c8263017a0bfc0fa81af01fe07fc2ae85610b5220740d889ad0c6611441298395098a0c2c30b828b15ce3e8209cc0ff017a07fc2b0813915c202f417f81f5035a03fc0ff85610a8e26e418c831711a504e617f80ff017a07fc382908d0742115463a91c703ea06b42b085470b6e04e44dc89b113661bcc31083350c9a3e246588e6b10220d543e187a90ade2bea09cc0ff017a07fc22a91c704c607d40d185610a8e04e44f2831f05de093a09cd1d30eda1da43e1880b0272330c4e74263817a0bfc0fa81ad034603fc0ff85610a8e00d41108847125e250c58d86230ce224fc22a91c71276299c49b423780b206345cd41d5830e234a089c659143503fe01a905c81cf005c6ea40c7a2d61d7a05ec3a7018e02f417f80e707824232073c0ab11c20bfc71b90eb041202f483d80c7211a0e8408980e71a26094c5a840e7998e2d42063c0c7015638dc05e80ff01cd044e08980e681ff))) (q (q (ReplayFast.packedGroup 6 0x6d681e903915b9056605c8b6c829b16244cb4133823600fc0c68a57162a0d241c982dc823305242e783ca822733746788cef18b630f45298cbc81fb038c06f8d8121ca187402f88de80ef044c03b83f5007e0634304832d0656482486e8151001e13fc280852902de0464177837b04460fc411480fd0742224c7cc40fda08e03f2089c18d01be09a200cc013003103f63bc822919c101de1fa803f097606340938609065a0cac0d5920921764374134800f0a1613fc280811907e20dec111890f12d216ac11484851ff23f640f3895e807f063401a845b08aa01dc07e814d09c613a40ac8133007e044c841832d065642ec86e8745001e13fc0b7811906f6186c0da88930b0a08ac49c41b5831a00fc07e845b029a138c08990dd02de046403b874502b20cb4007832b09fe0dec30d82488227053401a818d08b611542748159026601dc0da403f806a05341e2803f031a116c22a807709d205648658133021e44840cd82d6818b116c4c740ad817243b477e403f829a138c0ac8077031a00d41e2845b08aa13a4099845f021e185c01f898f215e161485d8112807f043c03b814d09c605440c6814b023200d4184821f08b6117c30b81cf08aa13a40ac813301fa049c05690af065a0cac85d81ab0a161404062890f0b56178c34a8415080e00fa056c45b006a02b401a845b08be043c0fe886300a223820fec617051632aa07dc18d01f5073e03b814d09c606340b7845b21ba00d422a84e902b204cc0dac45f021e185c16b4133863214441c783c50b5204ca0bdc28b1b45056622d810f08be185c0a684e3031a046c86e807701721ccc4c7414d88b6053485d80fd0369053607e845b031a0534255811b21ba06d20a6c45508b605341f683eb00220054282832d2371053607e845b0c3e06ac3ca41338dbe2dcc1f640fd88aa043c0c680fd0956138c272815902660eac2d785d308b6063422a8133075613f4195845f021e19d407e84e3095613940ac817b07260e5c29d80770706073c15f814c839f063422a8133075603f4271810f095613940ac817b07260e5c22d84fd0656117c33a85af0a7e14ec146807710360e0c2e984c1029905ee22d818d08aa04cc1d584fd065603f4272810f0956002c254845f0cea1264271828d02b2408c29d8077006a0cd44f585c102d62ad41c181fd04e104ce07e84e308aa0a34255818d021e13940ac902308b614ec03b845f02da05bc08c813f090212a40068c07021a05ec2968545072213fc8f282c9026617341278209039d05ee03b816d031a03f42728455021e12ac08c84a9021a003460384e302b205bc22d853b007602e415f845f08b6053430b838282b3180c1a182e70232431207ec455031a03f40ac816f071a180a0acc45501fa13a403b845f08b6043c0c6815921ba05fc13c83ab01e60e2c33a849b1219056607e84e908aa043c08c811b02b20d0c86282e682b303f42748455021e046408d84a9071601dc0c6845b001a0cb418c845f02b210bc486415981fa0e2c1dc807702da06342748455021e046408d84a9021a0afc22d800d065a0c641d0845f006a1404861849d0592185c580866d11ea185207ec45508b6063407e81590b764374196832b02de045c08d800d09fe0dec70f4159857e063427686cb22ee115403b845f08b6043c0bd800b008a046c18c8217208e40748f28158842f116c0bd804508aa0634005811b06320afc8bb807708be043c1a1867502b105ee22a83450692140c329845f08b6043c22a83490cea14141a28105057e063427686c722ee01dc0bf83931f960fac0acc66d029b117c22d80350c1a215c0bd40fd831a01dc07dc745021901de22a845f08b6043c0c680350212038c304861700ee05bc09e8119022e04ec08d919106320534146816b01fa13b4364828b198e03ec481815881fb0a3409d811b023204f4087861709d20b541e2838b018203f41458cc7171a3e847ce8f9507ee13020a6c07702760464304845f08b6043c0a6407781c6037c22a818d072a28ec3018076829b185c1458cc7198101de304807709c606d203bc18d08aa01dc28184ff01c6037c1ca9117006a28ec30481090206116c0a683c509d205ac2d18047012a0b9411f9173029e3b0c11a8c37062d05360c6845500ee140c1d5845f0c1245dc53d861e80ef00d422d845501be038c1ca814d1476043c22f860900ee45dc30b80b90516259410b8f4a836b02e44364077806a037c071839500ee445c51d8609021206341e2816b0a62011c14883a722b615740da42918c12021e05c8b1c80ef00d422f810901be038c3048395031a115428283ab010e140488b8a3b0206188c1e284e902d60b944fa8291062e172403b8b1c8c47182422f91771832187a043c50514762cdc88d816b078a021c3d1414d829a28f42838060882b00ac20a4607830e415a105d1170416181a30dc6b50545186638285ce8c2b185c320860d93b6276456d88768c1303947934607a05a05fa301c00b068917be03b85d2834f061c0d34355808e0d522f6c51922a206722c2d1870b0a372c1fc8070874b3a740978da6842f085c1d245e380e2178c1fc8e2906ae380a2f1ce2306ae38022d5d0c700e2255462e4229921e25a411482410b5517660c1888c8baf15ec89b45b98e32253a2d5cdbd1dd20fec7734585a30e0fec2038f52854b) (ReplayFast.packedGroup 6 0x22f44f881fd844622aa09bc4cb099227a408cc0050852277c134803f00120014271845515ee058406880050bf21af40ad81570d72133457b89d3114e279c3138273026d00260fe811904d208d41c28c7b017200142fc80090d861b0435c84cd08aa117c4f189e50a9a33a43a0423589ce0462115c03f1041046626784c9139609a41c480050232107423d8394823309a41c289d1000a200c1b8822b131a112c29086c9006a0462115c1fd01720824134806d064a00140b6905103362c720fec26909c609a4002842d182e07f413483c10453138c134422385ee04da10bc46d06f10826214800481d32c2c2f580e9048e0c0c016861683bf0d3c03641dd95aa30541148be880db00148418278803b088400e806c839f0fec1ee41ad8a42172c129815985a6159a002c005023f02e453940cb94b20d9a002c00502b22fec08f8bf315fa09040658ac1080e057e0978a8900fd032e34882231732032c5f7841b02be02945dd415f8d22088c5cc903117ee0d5c522411f800a05645fd80cb17de102c57e811f1732057c56080c3035a2f6c7da843f17760d4452241ad899e06b208fc0cb17de1f9408f8bda82bf032c5f7840b099613342648325081208ac23789fb08aa27fa08fc4cf207a1e843a8872901962fbc013824100fe482c0ee8ac08197032c5cc83e317b22fca065c02914c500160ac80cb000a00a45318217023e00140ac80cb0a2a0824264815f039e0b5455e84170469073e0148515064e1e343e68a930f221d441048be120f2073a0afc1590196047c00280290a2a0c9c3c8875100fe1e343e68a9302be073e16a8b0282bf00a428a83270f1a1f34549820909920c645f0400582be09e40ef811f0196056411f82dd039e2a5c564869115261f443e687cf0ea21fbc40383290e2a315c0028a9f10fe2aa20e7c1590196047c0ef827902be08fc16e81cf06d210341724369823e032c0ac84cd09921a4454987d10f9a1d443f7807f0e2a2b7c01e836f148e0da20e7caf917c22af454981cf00fd0b7620d8f26847f12243f2841321760cac1968be50a02290400883ef06ae10fc16e415f84f2077c08f80cb02b2057c5ee8a7d0f721ecc3a887cb15262f8490b8abd00fe2be20afc279023e032c0ac84cd099229dc1cb823f02be2784228823e85072e2c241415f889a057a11fd0bb0356301411f8a4a82bf291c08f80cb02b2133c26689c7099a0ee41dd88790d86055c0af86b9099a279c4e989e30d22129c1418bff1606284c54043978a9600f41cb83ab166a0e9c38a87f115250eae22681aa874f138c5ff43978996132433f436f93ba0f944f3436986d2275a0efc11f02b2032c0ef827886d3132c26684c913c20f944f44319881608d627189d683bf133c81e879d0f9a2a4c3da8a7d099208d45ff81df160508d6271841f13ad077e267903d0f421d443948027048201fc9058ac903bb049c50441ada07a1e843a89078823f0fd40ac80cb0a2a133c08f81df03ba06b418c8b9d08022ac411a84e307820e2460b83948633133c16a8235972a40ec1108b48835b077c0ee815901961454267802914c6102410b82d5035a2af481d82211549085e05c8b58835b077427183c1042e138c1e08035035a138c5948908842f0a441c784cb09920e5423989aa83bb077413841df83ba09c427181590bf6133426489e108ae27ba08fc1dd07ea032c0ef868b05ca1d6c27190bb180e06ac2808011042e047c3a3907915fe08d418c411f899e1e4c81e8a4117ba2f941ab9021023e0b7210bca770fca2efc6028357042d0b962678b0320f21d1c3c9903d06d1077e1fa81dd02b2032c28a84cf03be0b94581824120760da65f08a7721762f141a2cc1106ae2942172c75b21761f94603850100220fbc21f82e506332c245798357143d0b9628a84cf048240ec5f28bb706ae29020efc0cb02b214540ee83f5207e133c0ef840117fe2bfc85d8241180e301481d821717ba29dc11fc357177d077e0d58ac483bb0fd40ac840307f2101c0ee8b9d207e2b120eec0cb02b21a4428a84cf03be08fc81f8ab7152e29dc0ee423f899a13245c78ab1087e13dc4f08a4713cd077e11f8aed0d22009c1208b49146a3afc21584cf099a00e40ef833d09ea17b211fd03f21762b3c1ab8a1883bb2af4120903a819705640658bad03ba0fd411f8c15080e40fc56a423f8eb642ec60381ab0a0230740088a5d18120fbc21f835717a107760658bad099a13240ee8bd114ee2fa411f8c1509c6107c4fe81ab087e302211fc05b02b2133c265822906d22b543ce8031084e1ed41988a7d0a0230320eec1dd183a0d5c52e422980b6133c265822883bb032c5d690310a462b543ad8025182a04bc0ee4229a29608fa0eed03115aa05647178c0906de29f2065c1590a360b945e88319181210fc0058be9041208a41fa840315aa43bc60a87db0a0a11cc08383aa801710fc1c2834503ba032c275800a86330b945e881590a360ff41048a7d17d21ed43de878d16c23052172c35114b90b765db87e517890b5e120852685ab132c264846f09c627a2148c42305fe14bc56c844108e207aa13cc0b9169109c605c8b5e84d302e45aa423f899613248aa4235887e0fba115ca8717b62e6428d822988120822111c4cb09922d842018e30842f006c52542098f621e6451f41fd87120e520e7c7510fa1)) (q (ReplayFast.packedGroup 6 0x32342cf40d5823a1acc882830302fa0354411916481ab441400b8141006a05a429486b3039a2ad4087868b024e1c5c1e580d482fb05a400b85290d6644140e68303023a07740be8a55052e30640fb417d828200d40b480170a521acc88281cd021e2ad40e381270e2e0f2c0be4141828200d40f9810f078e404c0ef41418d66050409d8017023a05a40fd808d13d6154a0fdc017023a05a4359910522e6050409d86d50aa507ce00b91410a5234920b4c11d02d21acc07d813b01be038c88b839483bb1bec0fd41cf81723cec7888f211e92352c121855e831f12c42c790eb0ff905a64dd811d02d20eb20bbcee31d8905a601a810f02ee05a41e786a10d4e12c408783c121d60b648318e790892063a0bbc6a706060c141778489006a043c84691712026047e05c80f4823b05dc08e8303060a047c8b881cf006a043c80981f282ef073c08e8303060a05dc0848017006a043c16481dd0742437c0c682ef0e8a0c7c646895883bb00d40e7811d060a0c0c08781dd03e7047418281df905224820eec3b5042a404a08fc035023e073e37e811d06060c1417782bf002e043c0e7910523be2a54244814503e60e841e082d90afa323412641cf823a0c0c1828017039a16a470e892c839b0f3c8a08d248337114445d417d9cb63bbc6e4883903de199a0bbc2cd002d04de071823681df213c8788842811f097c2684017802e0424689808f015f2174490408f9a2600d434581270606023c07786fb170a3adc7288f0b1e12350c013851d02ee3b3c8708eff015e412a077c08f1a26055c6898017028e023c355867b0276043c8a78bb911260c54782408f802e051c882813b02820c0c6898c8d14da023c37d80ef0729023e41e80f713d62c7c0478642802f005c09b86fd0df615a209bc17d1a26058409b86ab0e8a32340c685d682fb005c0b084b9102a09b485d8f8d044d04fe88788d6802f005c0b086fb0dfa23ec54e401782fa005c09f8161026e0c0c6898035021e063407b85d7063e2dec0c782d90b9e03b487a417d991a058200bc161026e0c0c6898beb002e2b1c6464017827e2fac00b82b102f9063e12c84910d55005e68981370606058409f8beb002e08843458127079e2f24174881504da101c80785b8802f0acc18b81eb191a005c8cd413f831e1b4c0b0813705de00d408785290912051409f835517d6066c1d0871720aa1d720cdcbeb0442205a0c7c137031e1a8433c8161026e344c646818d19b1063e0878035026e058411085cf0d5607ac2448145027e063c2a080470385063e1778beb0e2e205a0b9c92b02710586689892082af230475b82c101ae247209bc18d111204dc7de826515de1acc24489bd1a2600d40878db90af6086c28184ff056e0a04427885d02e504de6898c95031a159208fc10f0795047635982bf0912043c08cc0b9031d035672d8dc909f63d2a065cfa317563cd2005c41108fd001e01a884c8003002c06580d5000202e479240018016032c06a80b90ae604643f587f30f261d441138e550a32001c79184651346451c1bf80010a86135c0ce4007a33a3acc0038c9a823316dc1138a111ca9035651981c70a4640c42b985370b9616dc8419033217638bc57a800d07ea2a6487483b901aa252c17480b922f2397a06ac48f0172035428c854f1a9a10e468040d5817239745308e648197002c29b85cb00da148c8189083206638bc57a800d153243a41dc80b91e7e371c79e8f4104763962036c0b91e3d00a629082f50a11002e2e58975070a004c19f8445042d0026207864e800f00840e6819c800b09a44f684e30232047c03684cb099209c40038005025e12843e487cd0f5e1e340e790d5019609a45e8800b181100164f6826909d2032c004806d000a2adc1c28a1906ba2b3c290865f0a6e0cfc2b18567089a11142e4856e800f01b40048157023e01b401484cf09961334264812f09421f243e887cd0e161ce43c68a3f09de0cf400380d4823301b408e840507fe2ffc09b8bc5068a01b408e840507fe2ffc08c8004823b00240368ac907ee2b1409b8ab703be0474567415786a2286209bc0cb001609a208ec005001201b456483f7158a04662f483f522b9032e08c8009023e01b426584c901962f8455e812f080a12843e6878d21aa2fa2065c1190012047c0368029023a032c0ee411d8232002403683f5026e2b241fb8ac5023a2b3c1ae8a18823b04644f68269023a001209bc3f5023227b4134806d000a10141ff8bff026e304408ec11d08aa3fda09bc11900da0d74528411d8bd213a4290819b0cbe2d6c33d811d062611045c54119845227b2061c035106900260b08137023200241348223018644c40ab815b806a05220abc16f099e13244e580050bd227241cf40c38232132409b8009044645344e0820913ae034400285f90d7a056c0ab86b913e207f400281610bd2082408c84c9099e272c06190ef026e046c11a4223800a05842f4820921de030c08c84cf0992272c09b84730446131411ac34d01c628ea111c161026e11cc08c84c9099e272c00282690d460a441c7839482c3082409b8119001203441348005099e13244e889cb13ae0584111869d090e05bc23c8d3d073d088e0688009023204dc264820913ae058426789cb13a209a400284c508f21d9a0b0c6270992270400285f90d7a056c0ab86b902c2) (ReplayFast.packedGroup 6 0x15b42b985750e8e142479d8ed70f5e00f423183e7235e3d0a005c829017232847a48e5b0ac2071c2db8f8522f221b41fa85730aea3cec76b9049238e118421f8faf001608ca023c5c90852011a031c1c70ac2157486790310016018c2e485cb0b6e151c1e0845508b614bc02380b90a862594056815902a5018e05c80fa801715842d3800b0852011c58c85d2808f15842e584e0801740c42b0855d219e071c0058063008e05dc0b8404780c6040c023816f0286063a031ca6d00c5011e5368107072a011c0469173031e018e05c8a788017471c08380cd05a2002c0318395008e47340469173031e4504116898b061602e478a4063801603341688107020640c42b0855d219e05bc05f8169026e063c092914100ca018c03481b101723234474400b819a0b448e385a70ac215742ab817102de046c0bb9141001611840be83710a1218b4263900d1241002e0908197082203840b0800a819b471c2d3855d0ac2155c066817102de04840bb914103260a34230839f082203840b0c1af036605841d48b1a832715840b88177228205bc091811b0aae15742d3817d06e2142431684c7201a24ca0bec39f087e2a620bbc16f0236471c2d38423121211dc2308177232a0f3a0b8c5570aba065c8e385a7020e15841ca8047239a02340499173038a118431d81eb0dfa24240cb848307d22a0a066d1c7020e40c42b0855d219e155c0e38171072a011c8e6808d012645cc0e28461031e03348359141087e131c11680b912ca3e5a0b8d1c7020e040c2b0855d219e02fc0b4813702e2063c8a0817d10ba0b7c646417d861e05f20c7d1c7067105f60558177097e223c17c8845197e222a09bc16f027604dc42e81b3163505c60928063191a24ca0b4c24f049229fc673857b024905860cb8a9902460b8c612415382a62b2a0acc871029e089c174881506b61e7c19388290f221d440258e63178645a463285731cb1054e5e188670e46368c91486911e460df464d414f844218020a3c3c1116612f20a2c0b9026105062b08616823b36cc72d40fb9b2605aa077c65f1d7a29ec60c857081db146c62040e9855a0acc0fa40d5825e372203bc2b30a82070c00a829c802f005c03b84b901ca035434f815081ab063403b84b901ca46240748077002e109422884b90c221f1c06a8d13006a043c0768c751bba0f241b140ed80ee03940c68d13002e03b407d831e81db01dc07484b9002e18443e38035021e0f2c03b84b9002e184407487c701aa183c0268d13006a043c07687170ea903b615383b51e8d03a6074801700ee183c02686fd0ad103a600b80770c1e1844026815881ab344c449408f8c5e0a0203bcd13031a005c04780fb01da05fc06a811501d204045bd8c8d11261aa408d8fc3124a01dc06540d59a2602bc00b86a9011e063468980d5191a33641b6828e81ab005c354818d011e03ec076804d006a344c36486d10db203542e7884f02fe045408d8fc3021e049c18a8dcd1cbe3d340b8814081db05bc7de86a90295023e00b808f0d5203a642e816081bb2fac461408f9a26013408180e301be063400b8035021e03a46c080dd011e28bc80d814f0236045c20e80ed237e1f8c281884b051d03b642e80ef062a0472047c04d1a26005c01a810f05de1a9434f81010276023c2cb889316f605fc13082bd191a28ec0ab88c101da21340d2868d122d03b684d877b214e2114489892304de247206ec0e3002e03a46c08d13009a040c06f818d006a043c34586c90da21b648c780d50b9e0bbc09d884f02fe01e488b8a3b09a20c7c5f58c8d01da29bc46388cb119a22fc462815703762004245859b0dea03742b581930701050605a8414823b397c7a68f571db23c541038ef0800b00143f041018d4a1a7c0f540fd9ba210147ab40fb95de1aa43a240f59cc62ba472a402f805e0f4472a402f805e00ac6e14061821207fa026c061031a344c00b80f501f60544166804d051e03f466c8c8c809b018407a80fb031a052c0b7801702a21a7c35282cd05921d146898035021e182c228842500661cac080916d093a01341354101884a182c3088893221a15dc75e83c9167503f607a801701fa482401940fd81ea01846898151031a005c07d82cd051e33640a581150d3e1a94164803501fa3edc186916d02a6138422285251a4a2ad458e40fd806a018407a8d1302a2063400b80fb1b42052c08a8fc305de0afc087889301fa07548ba80ca81fb224c2d38f0f128e032c67240f5821203d400b869f0d4a039407e86d9020103f607a813b002e1a7c35280e300c20394074818d22ca07ac0ff85530a4216a42d690db06a6306207ac061002e03940ff865f199a0e1a030c01709721a8c34e80f500c203f4080c0d503fd03f625c8d13002e1b6408080d722ca0a3c2f580fd1615040609e80e3002e407c6c086d9002e1a74351818d1a2607d42a98ac7031e402c12f406181ea04f40718017206a037c354810f1a2612e4351885d0d3a0634345812705920b34080828f02fe018488b8a3b06ea33840fc81cf09c215542da40f5802e1aa40878d1310ba12241d682bf112630d206ac25309c1005e68980d5002e051c057401781aa02bc177803502d2005c55a8489021e1c5c07a4017802e05dc08e801718361bf406a84b9091205a401a810f0606051405c8cd108c203e413d831f189a)))) (q (q (q (ReplayFast.packedGroup 6 0x29920a9ccef18c233f40468cf4828f159c000856282871acc05c83c282832ea40ff4057864e48a43c487910eca1ce406c807109ba366a02acf291b863bb472a80551a8d00be168802f1a72089c136881500ae0c9a09bc497038504ce85d8032824314dc08ec199000217f2083c0b91b7d00a601481ad0a7219f488340fd903e40c40b540fb9c3604e207ac16f040903a600085d0819734fc19a409d800207e2039cf0119423724790819f1e8501b62f0824b122d01761cf86b503ad013638080ab08a63342023c6f30c0d00ae378818880471464534869107a5002e0f581970925000602e802b0172000402e8023009a002c2ae85570b6e00bc023805d0046013400581c70b6e1c6c1fa80fd02821a2c02440479cbe398c6cc8517080a0c9c19b913b0f223964721873921fe03642f588d8805700040158a9500da002c110804d038e032c5ba804680db008c2b08295081e0272023c04d044200ac72d835b18d100ae1108023009a002c000855d0ac2155c0e385b70b9617240238029005e15b4015806d1cc6366420280f515d101b62db81c70ac2002c0268023008e155c2e485cb005215b417a822118922dd43a583f501fa1fb41ac868b235500ae2b682211cbe3d5c624874b0fda084c8d5868b1bb5008e005806d05d201b4110804d001600040e3802316ea00ac75c402380da088410f800b009a00042ae85570b6e31a47318e65004645a42b685730aea142472c8e43023a46c42d480670b960bfc3418c2280db16dc026806d00e602e4056cc691cc63994011872520de03b2039c06d001602e472f406d809a071c38d800100160174031c0b91d71013600580010aba155c0e385b7009a018c07480b91e4a395464d8d47015a14648bc812f0a9e15b42ba807300da1424769809b0bca179c2f4803d05063c8207ac68b04f903a600080b91e5103863a684f90e2502b672a851901a200bc0ce874d0fea3cac348880f09f20d82031c001044d013605c804c80bb002c015404d801600046e1802b80c608ca005c0010016108c070802b0172370a015c00101c2089c056802b009a138c0e3800100160fd4205842101c221c40ce80b90e9e1cdc3a387af00563cac02e8f2281c302b4005842107ea00040e38871177901762ed91af07ae417c231805c815b0134000800b0842102c21183f50b6e02e40178e551cc636647328e5d015a39642b9833701ea087c34586931ca634746238624815b1ef45e1404d81720004026886c80cb12cc38e404d8aae0004005804d15762a54210840b0aba01942d3845103922c8c1468267002605ac15f80e1015a0922070c4892362323461a40658aae002c2288342809b471c5c8400b8016138c00087050ac217bc8e38557172e21b2005c0ab009a0f04005404d81d21584230855d0aae169c07085cb00ca07ac21a8445028e22cc02684ba81d315742ab81970b8a12ea070c5a708c22a5455d905506821bf426284bb026610fc237915e813b15742b0856f0dfa480a046c02b01d101a609587212415006e6e88f51003e006a01ccd311a2a365c80780e91b11006e24485851ba23d7c0748e62800340c42ae8557038e02ac81990bb1c5e2f1c841900f07ea4504046801b020e000401c80b911063d4c3488f50807302ac04e8069153200e46b381211d1e03a4709409d84923234423403980e22054097803901723d7a034c0ab209200f48e3819701c100e605c8a751cc900060e39031206638bc84190bb07ea023400d8107013a17242e58bc72282403c192855d0ac2155c2db80fb00d2365c000803880d301a409b8d3081f7343c69580fb1b1500e68a081c7026e01c440a8d331ae6146401c8b7f182504de05581218d22220a034c0e904da01a200dd00f0036310c61e8c4514be30aa00dc01b0172328a083c08d013a17242e590bb07ea40c480790830aba155c0e3810700e209b40908d99013233fa090c5b70a3a06743a587ed00d202643928dd080d314740ce874d0fea16dc68a869106c2315c2b680691a05041e046908321760fd4818900f1c5e071c2db8107024204dc05c8d54826f026409781ef08723d4a090d04d1cc9041e0e38107024204dc05c8d1c826f02640978e630d22145454841219cba0264695410794d21d2c3f680e901f602647a882410e4903ee534874d0fea35346c48691101e13e4110836081d329a43a787370e8e1ebc1eb85b1092a417a046d0bb08b638bc5e39083206642ec04e894b05d217242e583a101564504818855d0ac2155c074887d011a211a074d163223a03a48688f4d01323612074cd2d0132397a046d0330022092407d82c7011a03a4284858103d503ee127903105de2d4415f897d0f8a43f4108895c813b40c485d8e2f178e420c819800d001e027455d8a95228215742b080fb0e0a29ac4b785ef0ba6168c3cd83bd12d60c3c31c40fb8156002e38e800a813b2aec05591410aba155c2d391c7013a038407d8745020e3574228819b229e1f7c0e44107857e3eea07dc8a10f2e05bc1ce84511645038624687b7019b20b4315887c813b471c055809d10fa02e47ac8dcd1a9e3d347ab8aa708d502fe17c91bb047102b68d890ff0b060ef42fb408d9fae0a72034c2c70a110196230844105fe0d1c81081ea8017002c05c8f491cb615742ab81c70b6e424c85d8d4b1b920fd44528a8109f2) (ReplayFast.packedGroup 6 0x148c197866b028e14cc0158503219e1e9c00782191259009e015866b0a46009c0a38533219e1e9c01a83cb049e12d417c8ab5029a3c62015c66b004e09f40154039849e0512015c0010156148c195832f212600ac127885d017204c42098c3f222100ae291866b028e172c169832f002222e40008523028e14d409f40278a460cbc00680270a6e1d0c591808f028d009e84180390a460cac197800f004e051c01a90cf0092116c291832f001e051c281837b002e0f2c1e0809d0d6a0e7c44b821900f202e46468b71009e233c4c388310056232a027c75b191101261228a470795009e37d829b004e3f4c33c837a8073148c195803516660522013c44708b24612011c5231f15007600e845b01fd007600e80b9083e109c20684250006169c63d91b7073a05bc04880231166427c24186d1141e17440b7905102ce052c05590330002456c6db80fd057e009c45680cd1a6e05c431081a6804f252c1b280511a6d008e001801d0b4e0e748af912d0a0613fc2bf80230272051a011c5d1003b00d43d6401b8172378a001c037207e01240118003180e107c006832b035641f427e8d891d4238947ff8cef179e0d2451284450e9e1c9c01c801b0b4e009c53b838d00fe3f747cd805b025a00747a84027804e3ffa01cccef09c6009e1af8fee8037008c02480370006107c603800f03560cac27f8fff19de3a84512874b0ec6079c6c48f510132006c0138251050e170c2c38fee804f086444b8ec10989006e6c48cef1ea2026411082490449000e01b903f0092008c84180270036400c7ff8cef1d42079c0014037813642ea001cea11b123894203812f000629a200dc0270092008c84181ab07ea109c04d804f051a322c807803900363aac6d68c7d1d5e39042ed803700d23a3c53b835f1d3101a605a805b0e2211a200dc1ab084e0fd40119083004e013c024809b051a322c0a980b90035013e22881aa804f012401190831b1e3a9c8048ffb0356176c1fa8427013638ac80280b5004e10cc1ef87b90ea2289467a4027816a3a9c013828d1d96321c67a803714d21d1c3d783d90e1216c4774805b08c600f47f14049887e10340c840238092420c027832b065a06ac83e8f272176403c27e800d06fe0d2421f806f004601a442e80711ac235ec6c38c3d1a9a1a4c53b81e70b7e0d842b98d7480e33c9c807885d035601a483e837f00de093c038807514ee338c7f680a90ba22b5c7a14075849e217479e811301320892011d0830092013c0d590bb20fa0dfc19584fd065a00341a4843f00de11145e7800f09fe142c79380231a563a4c53b838d07163a2c03f890f074a3a7444c86912076277410f8e490606086a011d0830092013c0d590bb20fa0dfc19584fd065a00341a4843f00de11145e7800f1e4e403c0118d7b00e23f545eb8391011a11d403a408d9af61de40ac8fea8047420c024804f035642ec83e837f065613f4196800d069210fc0378445179e3c9c8078a77071a0e2c03f8023048201c47ed8cdd1c1a3f6416b84071571008e6c3866912d2008a03fc4e300eb0f3c28f4071848240f43d0875108ce01fc711406f9d4640047f88d8b19e20b5c53b87470a563f7a034cd2b1d46369c7498e7314ee294c745404f8136107c21383f50092420c04b804f00d23a547f98d7d247a3862034c0691afe34a461d8d831a1a079c046406981723d2c72d869101721adc6e4404f812e109c807809b083e0fd4024908314ee06241bf815f02c202dc03880b5025e05a402d806902560904390807518fe013c037416981723d0205bc0b907ea0ccc28a8691016e396435b8dc682c30ccc5c081611a4e02dc6994161817235545c08333016e35dc0b48176816f1a442ed857308ca268c3ce87930fea1ed43e687eb07aa0f841ed849f0946162c31080b7030a10f20afd00f02be2e040b0415f82be26bc7528da918f23aa474680b50bb615cc02d903d0f3a1ed41ef8433051a46a471e415f82be33dc7f29007207a419416b415fa0f209043a38793207a43447074097883e109c20680492106025c6c28e211ffa3fac74e807f14ee06243a38fd906fe14aa04bd08307ea1034213841f0136057c0248023012e056453b8e8b19ba38341208ab905ad056670b8e9302b23fc204bd08300920fd42068427083e026c0af8023012e3a4c67181e70a9d025e841804907ea1034213841f0136057c011805b0ae6143c807817d1d460e94348818906fe0dac3d0879d0f261ca43e687eb00de129404b84d9079616dc2c541898b760f020bec0b90a9e079c65140239a5635ec6c58d0f187a29dc34881e7144a35d43a685730fea008c2a684f282d305a404641779a1a29dc685416983b6079c2a18c3b070a30e20b0cd111cfa10dc69640498092026c0b0803502d105c643c83b113c105a6107871682c3116c024415f9d3e361c7118ff920020566120815e8137148c29b9033028e00342278b2280930cb4006832b09fa0d2421f8f27201e42ec0d5908302b20584024809a82c305840f381e1222101260d590bb065a003419584fd069210fc0ac8445179e41f4007850b1e4e403c841804902c302e47a7404986fe0d7c2de8c3d19e2090432d804919ba1a2c3498391072611d428f8cbc82b331dc1af8e9e813705646c38e231ff233b48008241013618120acc35f0b7a30f46758cf10482)) (q (ReplayFast.packedGroup 6 0x89c335802700c221c48838815021209b4204802e819f096419a40cb903220aa030cc8d005219ac0138865019500a633582bf01aa008c000802900c2217443880b90b6e0e84067801b18d232a464d8cab193248ac349874b0fda163456e8575193e46c464740cf817202ac1d084e3238e1acc15a81431236256c42888490c51018633580d500022cdc2e48027021215c401c40298cd6035400085cb0b92009c03081090052134c01c401b817202ac7bf80510035018606a80d1000202e4055866b0742151c15f83c105b2068c42e80cf0912250c423893f1186014403084da819f1acc06740d189c61acc42e80d081ab02e401a8a49021204c2068c0b9019f0ad44a240778d9201da029c00100a5009613a80248153103c05440bd82c613c205dc22100d6060409a40b79a76076205ac0b91c8902ce23680ce815305d422140a5814a38a46fc83f71c450296813840522c1026e01a83b110bd0266146816a812f42d442f401d803a02e40048023012d00761d0801d2176025e0ff90d881231dd4381408f8612005c183408da21618d456840858796002203fce5518d20d747304079800207fa03ac09d12e101ce5618fc080e33ab418740259282348c0128d9e80df16a42d285a70dce3a22030d0370fb1012e81f8964808b242c492403197da06fc1ce402b9f3e39d41208d6280430e8400e401f8172002200ac521028d00260048015012e40c443640158042002400a801f081610fc27b8473216601141ca400980560024010803103f2467489a402b9b92396c00481c71e422dbc624874f0f1e01bc004800101de005600480151e9600ac0ff80010cbe14847c5402b802a3d2c04880151e96198c01085250831005600a802b226a00c671780208057000c00ac0151b923d142038009038e234200ac015003f018400440158012000400a80851e9500568188f211e8a100c03940098042007c1fa8009002a42ec43640158a6e10fc8598343002a0fbc28085f1166e285409c4009803e00ac6e4913500123d2c20480031e410026010800900223c3c59d402b9e8e007c1fa80211942023479080a506ae3cba00fc01f1b9201c45b780311e8e396c0158f0100963c3c7a5404b8a260084650804b0c8a1d343fa88e506ae3bbc8de8f2e80e3007c6e4903100fe00ae03c801f9942007c010802b0e6a03640598eef00e23d1c5b78357081a40bc797407180ea0084650801f00561cd406c80b31dde17d4058808f00e20084206886c811f14dc21f8ecd0a120fcc19f8371039101d6650801f00561cd472d80d901663bbc0108075087e3b1c206840b1e4201fc7a290ad03a625b203acca11e5e0d5c7a3852310d901c6471909103a60aac0e8402b8e9a00846508e5b00563d2c20785e9012214945128f470cbe293c2b48613002204741228fc28057396c3a6802114d232440e981d10cd6080c8ce886c804300ac0108f4b084a0fd40388c9111a101c601580211e9610940474021805632840108e5b00963c0403884271b9229a40e38c9103a619ac1014071804217e403a80711b9101d66508e5b009601d2010c74f0f1e00ac1fa8ca11cb6008428e8099064e3c8204cc51d194200843a687f50e9e1cdc3a387af1e86176c01583f5084e107c6e48a171e8900ae7a18ca100563d2c2ed8e5b0042147404c8dc9016a100404d87470e9e1d343d787370fea46bc06d8c2f08c6049c24a868b09863d1204dc0991b92396c0158f4b1942012c5348f01038e32440e9866b040601c204cc099012f3d1c650808d012e3c8204ccf4300563d2c8188f2107fa01ce468810903a100de120871a805700ac7808f431cb607440398dc9013240c432f85211e4243047778c490e8e1d9405d82a1006e3ad204cc08d206a3c82039cca11cb600ac068807321763d1c04bc35700063cba015c0971e8604246e483ff016a3c8485d8f470056396c6488bd4812f025c6e4903516de197c0848f0111da17942f58310812f3d0c05a8ca1003e036439a874d012e3d1c5128e5a812f42ec047409196de023e090886c811b0c9459d407f83a2234203cc1091b9101d60848f008057352c068802b025a3d148668f1080e33d0c7a581291e4101be8308f4a80d30fd475c90f912c9016e6ef918d13f1013e08185950a7208f40e38037020e016c034804f000202f2034ce511e062254785405b8a722f3c2ca823d02ca000407c803502ea016c23e845b0e2e0f2c2068c1e80b703dc8488539179e013c2ca823d02da05942a98001006a17c460c80fb0c7e117c6ee8901170e137a027c0370b2a14e411e816d02ca03dc2a980f300b6013c063405b8a7208f42ca816d02ca03dc2a9825b0491013e027810308ba04ca027c5950a7208f407b803501e6040c5e7800101f203ac0d18547028e3064291910910d226645bb898308b61bcc326881110161f743b482a9130a475442d40378a720472015c0d51a95009e28184ff028d008e2919093065e0cac0078027004602ac00085c90b96420c3ad8e2f006e013c01580b90262444489b8c8d187d00ae2e485cb009e000412782490056016c88783a280b7416c22c819704fd013e09c804985a6051a015c911027228da011c5230656008c22c85868017199432a800a8047008c013c523065e003c3358147219e14cc01587a7006a0f2c01380490492244427483128093) (ReplayFast.packedGroup 6 0x30e061893e8153063401f87d4813b42342ea409b82ca02a203ac70100e901de0b780d88087146483c80e122a5006605c80e5002f00fc00b8489057e046200bc0170032054200bc0fd0492005c01f80fd00ee0b2406580190a1a1d1404e8aab031a052c021814105460192021c115018e083401980650006010a03bc0fd00ee0c1400b82ef057e00fc2e883a11f722a3c04d40fd8196023a00bc0010196023c7d88019031a052c08b80770a1a005c00080cb007e0b2c0138b370d123b04829806506f60ac45c5803a819700641cc40078196001a07dc7fb0e8102ae0c1818b015503e605683b3132d029626088b523ea0292077c899128601ac057404f8586013a076c0091a4903ae35a806481cf042400090310172039c5a28c5e81cf40c4084816b08be115c146805300c9032e1d080cb18e502ae0c380aa81cb00fc04240e39952037e1ab8f36806b00d42c940db806a30fa04ac0350129036601a82a481ab00d44c340d1806a20fa067c035096d033601a8848819700d406640c5806a3762060c03510a902de01a8874816300d443e40af806a2202056c03510bd02ae01a882e814303dc0504085806a1c5c042406581fe0192053cc5514b600ba04bc0012241022614683490a7e206a041c28d00a501de00c8da080e73324740835d229101a62d3801080cb0f0400f405b83460b644b94059913202d417e88fe805b00b48e74055814e0efa027c31d0efe2034324402f80b6041a012c03500b200bc012845b010500be0178025079500be01780258092047429c8072802b167437785c68013015429c8009009e00542d180688013000405c8055004a1bf4004910f0a4601dc2e94009800202e402a8539004a02ac2ad8edb167a04e42d48e7700ee002400683310b4e019203bc0010a7a21b2039d08302d501a676d825280af14b4896833480ab015433580250dfa174c2d281470a4602e408480250dfa174c05585a30b4a013c2949055001221b403289070706263a02ac0250dfa174c2d185a5009e14a45e3816a809f3ac400a4025804a013c012802302d6009401180af004e000400d8673059e042407b810b0492079416c83c101721ccc062404f804600040b584d5009100960128539023a008c05780010b9202b4027805500ae0a647d38f7880af0b6c0394055800202e400b80ab191a022461f8c30809f009400080b90a72047401180170b921bf405580891aa6351c6aa8d411a0e17744138d4f12a6013c00b86ad012e3512027c0b9079e032c1c291a0804b02bc000910f0a1614e408e8023004e172405686fd043e19cc124824f00e6013c08482af059e042c0128033053e0ac40f281eb079e07a433d80b9016201a402b805480e71bf403b80c110460f3c3368431131d013e0578001049e0bbc1248539023a19cc01180270b92005c1d0804f077202dc1e780cb071214b401e8c01095a118431d8395107a01ca065c88700ba18ec14640b7802e1bf4355867b1012047a027c539023a0f044a98a4709d6441409b8b45009e0ae2057c5c902e502b628285070a020d2c59b40a1803243ca04dcc851f65025e178867d05f102464bc80ab075d00e62628091194900462e883c1032a1c1401f80ab0c323b9489085a30212138c841845508b62e9401c832b065a14040078011192611f41bc833508fe049453f830e80bf017c033839e80633a6c018404382de460a018c1bd008600c2024c24f005300a404b80490ced025e42e80010172025c05582f9187e326204bc85d007e19ac05c82bf015602564cc88451dba24a2024c0950092093c05740498dfa1484330869f0091025600080e6811b026c1444089812e2262038c03311cd01b68418a4680b3197c08e8a070a6a14cc08040458f861cb421d815d02aa0282016cc6703da078463e402b949a00f200cc019049200aa00cc02b01be038c0c68019041604ec1274019808a00b407280e3002e016419884ff0032087202cc02d01ca06340368b9300b101b601680b9031a01b4283805880db00b451580df01ca06340368a3d07e203e42bd82ec80db25944c7405982060792022ca8d005500b6569802b80b2037c07280e3007e00d40818109002e00ac01686cd0c2e28ec0228c8d012a072c47e832101122052022c617017201140ab8f0a805700ac00b830880570164081818d01be038c015817f222e0c7c00b8109017208e477c8c8d02ad00ae08d813b027a005c084805901ca00fc11c802b02ae1d5c7ba402b823604ec09e801701ca00fc454802a80b3042402c4061811a0aea02cc1ff000200fc01a83cb005f1c5c00f401b8cd600a400d802f006a3b242a38071002e016403084e309d23ab2030c01705de0e8415f83c905b217644758ab500da1674864405980e20184646866b0052006c0178529006a009c1e584eb09d2016417086aa80e3006c01a8a490cd600a400d802f006a1c1c038803f0795018600d87ba805f0edc131401b805219ac000801b09aa09f200dc0010172008c05583a10cd60afc01780611936006c8e380b680c316dc00080b9005e008c03080ad1a0e0e8415f80cb1956006c084845b1905032e05c8b0f019603b43c587ed0e4a04246e840cb817204246e640ad815a397a030c0b907420afc08484e3003631a464d8cab161e312a017c023005219ac01380610196219406780230172))) (q (q (ReplayFast.packedGroup 6 0x1c2db806506fe002c64d8ca9193e30c40a781b48017002c00380cb00020014032815b003a02e4010805d163900860008023004200140328fcf11c2014416280ae8047032c146800b000a01940038001110e02841d0801d004a0024228919d00b2263c26280548043001c002806506fe007405c85b71dfe3bec6a18f0914da06d2002c01d0016000427184eb0042116c002898f005e043404d8c548043117c030883c8027001c00180ea8017001c00080cb110a019438280610139001e01080370072001c005838500022fb401b80e720520a341c9802121e2465c8e38abb006600f2005c037000e014c01185390042169c0008013208a022c005855b006202e44344031800220f2009c037000e014c01180210062000400980b902ae21a2009c021006e002400980a119ad004e01b800700a6008c29c80210b4e000405c915b10d2004c005855b1fd2011a005c00b013d011e000800707720e8412782ef016900de010801d010e001c1c285d08043001c2d380211f0e00841078007002e008483982bf005702ac00080b905d623e40588051006d008601080070cd6009c1c483850036092401e8079005601dc19a402b8042006c12480470da219ac2e58007000200ac2ac82ce808f008402485cb000e0e242d380b303d6011c12480671222042c2ff4047803600860038859003e00840238017003e009402586fd01ce013c2628063019d013e003801f0062011c01a804b0492019c01384510192020c1de80748097415400340478002001c59b80270b4e1c140ca80450d36116c082845500ae2f1c2968b3902fe0dcc23a8d21055a01c201cc16b00460066010801e800f000400380650072007c0238019004205ac29c859101ce06540864021804242ea023c00700c2019201cc00700ca41240008019004617240b580610c79006600c91df00ca1c14236845b06f2003c1964019800e0194000816b00de1862003c01900624124124888d01720afc01c8f1d193a0ddc3fe80470ba2186469283a1061e02fc0608006808f0924000804905360c3c0478f81059e1bf42a44039a092092401c802500920c3c5238064807300048248249006200e438080d70b9e1e9406e40398ba20e840009049049202e415f80310b6e00e42d4806f17d6034445f80d511fa033402340398ba20e8444685b70c323494187833b009500ce8db919d037243f4228883a806300e42e88c8d006200e410f904912f6438401e8393009d00c601c821f0002039c6468067209225ec87091b1000605ac01980990062464c8354039991a00e4824821f21c200f41c48a6d009f048c19a4039809e412410f90e1007a1a1c0918389164200e400082bf072a016c25780a880b7087c06282c501dd013e110920f186235241a883571a8e008c6a8403982723f3a01bc0b900ca00044f788f9016200dc2a886f300f6016c0f84037817227bc05180b0800302e401b801d000602e40008073009e025c03581c700ca420c81f809320c61ad46e2846300720d5c6a48e571e722a043a387af0b62224403cc47b066900e62319083009e00043e98097038e30c46348cab15021d1c3d785b11946103400b803880e7038c035404f80d602e402780731952000c06f407380f201ac03980b9038e16dc03f809506ae3cb45218e56812b327c5218c6880ff000c0274079809e02e40358c3106ae000c6a4407381d201e405c807300ca0ea41c48095049228ac53f8334809f02e401bc037018603a40008385163900de05c8079057e01cc07483a100d600043b580c7006e2f9c6b6870105d627c44f786970d22013c16489b4806f02e4035876b00021d640e385b701b20fd403f835d006e31a203fc1c71e3e290c03f40d980f201cc06380170989031e00080731441030e0328073800241cc063800120e61c14772803f08aa01141738072810302040618ed10666290c5b440c7802201e2006c00d0026389a061c5a10e761d8412a40c1824e030448b895701860bec37640c18df2259c0604061832a0182060c945155e25da05bcccb0449025615f82cd0129022606086c5016d01ae03c8017000202e4035889901123d5481f8e3a811300042e8807909120afc271811880d7000403c80190ba20e8415f80b911320bac0848e3b17ce138c4ca40438d22101c021406181ee0114086404b927e25140888932808b0424002c03f08aa0014382845f003a032c146845b018e263c022861f17a6138c14582f3036d011605c800902f5001622d822b00d6138c274810308be334c1d08455032a00fc05c8899131e02b44cb899113321bbc310804b01120364070896100f609dc2ce86eb04ae1ffc3fb80050516068c39680450cde1abc03083011241038603583a119a6116c22f845513220654081804b0456022406c898f0172138c274903f0b6614bc4b240d99332265c05c903f0bf20e1c3758cb712c20c8c5a2404b933226444cb80b9045613a466983a1009617e46b7828f0be61bac1a48961012616cc07a817e80970e8427480b9132e26444cc897f01e203644c784e30095036631083cd0a5e10ec2cb80fb0f8102ee2498d5906f501ae07c801e808b01ac39f804508020fe405d40978e0a025a065c01d02d5031e21480c680e7187c629829309c622640978072805f00bc4c740c7a06a05ac03c80251042185c6b787d30381) (ReplayFast.packedGroup 4 0x19b2004c0090efe001c4cc8ba31321002605c92190b320022000c01f000203e2006c0010149002e0008cd2801300044f940078002265a002c0b9010a00060038009001a1744841800b207e0e840018005000202e415f88c31eee036c01688ef0f0e078c2718c69194e010c67c400d800a006c00c400b8016001c77291df000a01a40f5400b800e17441d0800104623234001800901721b2c382801300ca003402f80d31c89001e003870101720014335804d1dca173c2d382e71639001e0048007000a002c00d801f0022019401d839b004e34bc01a4011800a002400d8abb152a007c0148705238e29ac0f580b7191a097405e8334801700240088beb003a001400b800a803b02e48e38543163900462e883a11dca477c00080b90b6e230c00888f9238e29ac3ac88f311aa1dc41178080802317441d08005057e0baa004c21f000e16dc05c80091952327c634857318e20682005c005057e17441d0802a8013001400480171131002600e80090b4e03b2004c0b9000a019400480ed08aa00442d2800a803b02e400282bf049e0bbc0c1831b0ef6429c09382490402335c00e8089238e0234058401d8172001415f82ef03060c6c3bd90a70002007402888d500fa23cc8e38091126223e200ec00100a223fa005c34316390016002801d0172)) (q (ReplayFast.packedGroup 3 0x5e422d899c801702b44cf889f05fa15e2000c009015a001c1428005000226843df84551351002600280011336001c37b80ad050a000c0058b0d0efe1e0440687fb0a9a1d0435f80090c7e44bc323400b85fa02b4003828500060014000854d007e0be44c591a51d2200543fc880d08aa227c6fd845b113900264c7845b0009000e1d980ac80030004271845f08aa043c00182bf1132060c0044003808a000c22a819508be116c030881f021a03cc005802500820034053898e8017011400186ff08aa116c008898e80071bfc22a845f08b60004793908300060cb4036800b00c2207c294800f01760e7a008c6ab1cf6) (ReplayFast.packedGroup 1 0xa2afc002803f000e000c00080ad0a9a0024142845500161efc44d82fd0352177c3be86bb100a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27529 : (runProg 6 (evenMask 217) (s27529,get4 s27529 0) p27529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h70 h76 h82 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7841,(R u1 Z4 1)⟩,⟨Z1023,Z5844,Z1023,Z1023⟩,⟨Z2146,Z6660,Z2146,Z2146⟩,⟨(R Z2988 u26 26),Z7139,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4874 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1200 32),(R Z6066 u70 70),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2343,(R (R Z6765 u68 68) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z594 76),Z5285,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1535,(R Z6212 u82 82),Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R (R Z6887 u70 70) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7505 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5514 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,Z6456,Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R (R Z7020 u70 70) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z7650 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5964 u68 68) u82 82),Z1077,Z1077⟩,⟨(R u108 Z2174 108),Z6706,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),Z7159,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z377,(R (R Z5111 u26 26) u90 90),Z377,Z377⟩,⟨Z1343,Z6112,Z1343,Z1343⟩,⟨(R Z2370 u38 38),(R (R Z6799 u68 68) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3213,(R (R Z7281 u82 82) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6280,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2569 113),(R (R Z6906 u70 70) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R Z7524 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5565 u26 26) u90 90),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2030,Z6555,Z2030,Z2030⟩,⟨(R u63 Z2826 63),(R Z7044 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,Z7729,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z113,Z4782,Z113,Z113⟩,⟨Z1095,(R Z5999 u68 68),Z1095,Z1095⟩,⟨(R u108 Z2218 108),(R (R Z6728 u68 68) u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3073,(R (R Z7186 u82 82) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5194 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1399 32),Z6143,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2398 u102 102),(R Z6838 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3242 63),Z7356,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z709,(R (R Z5387 u38 38) u102 102),Z709,Z709⟩,⟨Z1809,(R Z6354 u88 88),Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R (R Z6946 u70 70) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7545 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5676 u38 38) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6580,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,(R Z7084 u88 88),Z2875,Z2875⟩,⟨Z3721,Z7775,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4818 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z6026 u68 68),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6746 u68 68) u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3112,(R (R Z7212 u82 82) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1482,(R Z6176 u82 82),Z1482,Z1482⟩,⟨(R Z2479 u44 44),(R Z6862 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3261 127),(R Z7459 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6388 u88 88),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2691,(R Z6986 u70 70),Z2691,Z2691⟩,⟨Z3542,Z7577,Z3542,Z3542⟩⟩,⟨⟨Z983,(R (R Z5803 u38 38) u102 102),Z983,Z983⟩,⟨(R Z2108 u33 33),Z6615,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2929 49),(R Z7116 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3765,Z7812,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7851 u118 118),(R u1 Z12 1)⟩,⟨Z1051,(R Z5879 u70 70),Z1051,Z1051⟩,⟨Z2156,(R Z6667 u118 118),Z2156,Z2156⟩,⟨Z2992,Z7144,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5064 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R Z6080 u70 70),Z1235,Z1235⟩,⟨Z2348,(R Z6775 u68 68),Z2348,Z2348⟩,⟨Z3175,(R Z7264 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5294,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6223 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6892 u70 70),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3317,(R (R Z7510 u88 88) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5525 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2007,Z6518,Z2007,Z2007⟩,⟨Z2768,(R (R Z7025 u70 70) u118 118),Z2768,Z2768⟩,⟨Z3632,(R Z7658 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5976 u68 68) u88 88),Z1082,Z1082⟩,⟨(R u108 Z2178 108),(R (R Z6713 u68 68) u70 70),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3037 63),Z7167,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z5160 u38 38) u102 102),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R Z1366 u31 31),Z6119,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2377,(R (R (R Z6804 u68 68) u88 88) u118 118),Z2377,Z2377⟩,⟨Z3222,(R Z7289 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z676,(R (R Z5336 u26 26) u90 90),Z676,Z676⟩,⟨Z1758,Z6290,Z1758,Z1758⟩,⟨(R u49 Z2595 49),(R (R Z6910 u70 70) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R (R Z7529 u88 88) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5576 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2038,Z6560,Z2038,Z2038⟩,⟨(R u127 Z2841 127),(R Z7049 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,Z7738,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4791,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z6006 u68 68),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2235,(R Z6733 u68 68),Z2235,Z2235⟩,⟨(R Z3094 u44 44),(R Z7196 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z5202,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1428 76),Z6155,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6844 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7392,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u70 70),Z5399,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6363 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2652,(R (R Z6950 u70 70) u88 88),Z2652,Z2652⟩,⟨Z3489,(R (R Z7550 u88 88) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z971,(R (R Z5791 u38 38) u102 102),Z971,Z971⟩,⟨(R Z2081 u100 100),Z6590,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2891,(R Z7088 u88 88),Z2891,Z2891⟩,⟨Z3742,Z7784,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4822 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1181,(R Z6032 u70 70),Z1181,Z1181⟩,⟨Z2312,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2312,Z2312⟩,⟨(R u108 Z3116 108),(R Z7228 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5232 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1496,(R Z6190 u82 82),Z1496,Z1496⟩,⟨(R u108 Z2497 108),(R Z6868 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3266 63),(R Z7484 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5427 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6396 u88 88) u118 118),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2698 u100 100),(R Z6992 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3572,Z7617,Z3572,Z3572⟩⟩,⟨⟨Z987,(R (R Z5807 u38 38) u102 102),Z987,Z987⟩,⟨Z2121,(R Z6623 u118 118),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z7120,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3794,(R Z7817 u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R Z5954 u68 68) u70 70),Z1058,Z1058⟩,⟨(R u108 Z2166 108),Z6691,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3008,Z7149,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z5084,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z6092 u70 70),Z1274,Z1274⟩,⟨Z2354,(R Z6789 u68 68),Z2354,Z2354⟩,⟨Z3194,(R Z7271 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z5307,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6238 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6897 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7515 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z6536,Z2015,Z2015⟩,⟨(R Z2777 u38 38),(R Z7033 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3641,Z7677,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4768,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1087,(R Z5986 u68 68),Z1087,Z1087⟩,⟨Z2187,(R (R (R Z6717 u68 68) u70 70) u88 88),Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z7171,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z5166,Z406,Z406⟩,⟨Z1376,Z6131,Z1376,Z1376⟩,⟨Z2384,(R Z6820 u68 68),Z2384,Z2384⟩,⟨(R Z3227 u118 118),(R Z7308 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z690,Z5348,Z690,Z690⟩,⟨(R (R Z1762 u97 97) u100 100),Z6314,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2610 49),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7533 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z950,(R (R Z5617 u38 38) u102 102),Z950,Z950⟩,⟨(R u36 Z2048 36),Z6567,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2850 127),(R Z7054 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,Z7755,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4798,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1129,(R Z6015 u68 68),Z1129,Z1129⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6737 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3099,(R (R Z7203 u82 82) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z459,Z5207,Z459,Z459⟩,⟨Z1447,Z6160,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6849 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7400 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u70 70),Z5409,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u36 Z1822 36),(R Z6372 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2667 36),(R (R Z6956 u70 70) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3496,(R (R Z7555 u88 88) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z975,(R (R Z5795 u38 38) u102 102),Z975,Z975⟩,⟨Z2086,(R Z6595 u118 118),Z2086,Z2086⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7093 u88 88) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3749,Z7795,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4832,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1189,(R (R Z6046 u70 70) u88 88),Z1189,Z1189⟩,⟨Z2327,(R (R Z6755 u68 68) u82 82),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5249 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1502 32),(R Z6198 u82 82),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2510 49),(R Z6873 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z7497 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5474 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z6412,Z1911,Z1911⟩,⟨(R u49 Z2705 49),(R (R Z7007 u70 70) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,Z7635,Z3585,Z3585⟩⟩,⟨⟨Z995,(R (R Z5813 u38 38) u102 102),Z995,Z995⟩,⟨(R Z2134 u97 97),Z6632,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2955 113),(R Z7126 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3816,Z7822,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3874,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1072 u81 81),(R Z5959 u68 68),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2170,Z6700,Z2170,Z2170⟩,⟨(R Z3015 u90 90),Z7154,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z365,(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),Z365,Z365⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6104 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2361,(R (R Z6795 u68 68) u88 88),Z2361,Z2361⟩,⟨Z3200,(R (R Z7276 u82 82) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z5324,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1623 32),Z6255,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2548 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R Z7520 u88 88) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨Z2025,Z6543,Z2025,Z2025⟩,⟨(R u63 Z2811 63),(R (R Z7039 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3661,Z7717,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4776,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R Z5994 u68 68),Z1091,Z1091⟩,⟨(R Z2210 u44 44),(R (R Z6723 u68 68) u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7178 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5183,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,Z6136,Z1390,Z1390⟩,⟨Z2393,(R (R Z6827 u68 68) u118 118),Z2393,Z2393⟩,⟨(R u63 Z3235 63),(R Z7317 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R (R Z5383 u38 38) u102 102),Z695,Z695⟩,⟨Z1783,Z6338,Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R Z6937 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R Z7538 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z960,(R (R Z5623 u38 38) u102 102),Z960,Z960⟩,⟨Z2064,Z6572,Z2064,Z2064⟩,⟨Z2860,Z7067,Z2860,Z2860⟩,⟨Z3706,Z7765,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z6020 u68 68),Z1167,Z1167⟩,⟨(R u108 Z2280 108),(R Z6741 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),(R (R Z7207 u82 82) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5215,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1471 u31 31),Z6167,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2454,(R (R Z6854 u68 68) u118 118),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7407 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5415,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1830 36),(R Z6379 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2682,(R Z6972 u70 70),Z2682,Z2682⟩,⟨Z3521,(R Z7563 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z979,(R (R Z5799 u38 38) u102 102),Z979,Z979⟩,⟨Z2102,Z6600,Z2102,Z2102⟩,⟨Z2912,Z7108,Z2912,Z2912⟩,⟨Z3760,Z7804,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4870 u38 38) u102 102),Z300,Z300⟩,⟨(R u32 Z1193 32),(R Z6056 u70 70),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2331,(R (R Z6760 u68 68) u82 82),Z2331,Z2331⟩,⟨(R u127 Z3152 127),(R Z7248 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5281 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u32 Z1514 32),(R Z6203 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2518 49),(R (R Z6881 u68 68) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7501 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z5486,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6440,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),(R Z7015 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7645,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5824,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2142,Z6644,Z2142,Z2142⟩,⟨Z2965,Z7134,Z2965,Z2965⟩,⟨Z3828,Z7837,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R Z7842 u118 118),(R u1 Z5 1)⟩,⟨Z1025,Z5846,Z1025,Z1025⟩,⟨Z2153,Z6662,Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z7141,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4875 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1201,(R Z6067 u70 70),Z1201,Z1201⟩,⟨Z2344,(R Z6767 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7256 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5288,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1536,(R Z6219 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z6888 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),(R Z7506 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5515 u26 26) u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2002,Z6458,Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z7021 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z7651,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5966 u68 68),Z1079,Z1079⟩,⟨(R u108 Z2175 108),Z6707,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3025 63),Z7160,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z378,(R (R Z5114 u26 26) u90 90),Z378,Z378⟩,⟨Z1344,(R Z6114 u88 88),Z1344,Z1344⟩,⟨(R Z2373 u38 38),(R (R Z6800 u68 68) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3215,(R Z7282 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5332 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6282,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2570 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R Z7525 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z917,(R (R Z5567 u26 26) u90 90),Z917,Z917⟩,⟨(R u36 Z2035 36),Z6556,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2834 127),(R Z7045 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,Z7734,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4784,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z6000 u68 68),Z1096,Z1096⟩,⟨(R u108 Z2219 108),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R (R Z7188 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5199 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1401 32),Z6144,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2399 u102 102),(R Z6839 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3244 63),Z7359,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,(R (R Z5388 u38 38) u102 102),Z710,Z710⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6358 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7546 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z967 u81 81),(R (R Z5679 u38 38) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6586,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2878,(R Z7085 u88 88),Z2878,Z2878⟩,⟨Z3722,Z7776,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4819 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z6027 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R Z6747 u68 68),Z2295,Z2295⟩,⟨(R u108 Z3113 108),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5228 u26 26) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1490,(R (R Z6178 u82 82) u88 88),Z1490,Z1490⟩,⟨(R u108 Z2491 108),(R Z6863 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3263 127),Z7467,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5423 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z6390 u88 88),Z1871,Z1871⟩,⟨(R Z2694 u100 100),(R Z6988 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3547,Z7596,Z3547,Z3547⟩⟩,⟨⟨Z984,(R (R Z5804 u38 38) u102 102),Z984,Z984⟩,⟨(R Z2109 u33 33),Z6616,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2932 49),Z7117,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3769,(R Z7813 u118 118),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3858,(R Z7852 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1052,Z5915,Z1052,Z1052⟩,⟨(R u108 Z2163 108),(R Z6668 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2997,Z7145,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5074 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6087 u70 70),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2349,(R Z6776 u68 68),Z2349,Z2349⟩,⟨Z3177,(R Z7266 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5295,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6224 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,(R Z6893 u70 70),Z2541,Z2541⟩,⟨Z3318,(R Z7511 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5531 u26 26) u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2009,Z6524,Z2009,Z2009⟩,⟨(R Z2774 u38 38),(R Z7026 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,Z7659,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,(R Z5978 u68 68),Z1083,Z1083⟩,⟨Z2180,(R (R (R Z6714 u68 68) u70 70) u82 82),Z2180,Z2180⟩,⟨(R u127 Z3045 127),(R Z7168 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5161 u38 38) u102 102),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1369,Z6120,Z1369,Z1369⟩,⟨Z2378,(R (R Z6805 u68 68) u88 88),Z2378,Z2378⟩,⟨(R Z3224 u118 118),(R (R Z7290 u82 82) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z682,(R (R Z5337 u26 26) u90 90),Z682,Z682⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6294 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2596 49),(R (R Z6911 u70 70) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R Z7530 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5577 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2039,(R Z6562 u118 118),Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R Z7050 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R Z7739 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z6007 u68 68),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2241,(R (R Z6734 u68 68) u88 88),Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R Z7199 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z5204,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1430 76),Z6156,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6845 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7393 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z719 u70 70),Z5400,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1817 u97 97),(R Z6366 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u36 Z2653 36),(R (R Z6952 u70 70) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3491,(R Z7551 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z972,(R (R Z5792 u38 38) u102 102),Z972,Z972⟩,⟨(R (R Z2082 u100 100) u102 102),Z6591,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2902,(R Z7089 u88 88),Z2902,Z2902⟩,⟨Z3745,Z7791,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4823 u26 26) u90 90),Z261,Z261⟩,⟨(R u32 Z1184 32),(R (R Z6034 u70 70) u82 82),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2318,(R (R Z6751 u68 68) u82 82),Z2318,Z2318⟩,⟨(R u108 Z3117 108),(R Z7229 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z512,(R (R Z5234 u26 26) u90 90),Z512,Z512⟩,⟨Z1497,(R Z6194 u82 82),Z1497,Z1497⟩,⟨(R u108 Z2498 108),(R Z6870 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3267 63),(R Z7486 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5428 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6398 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2699 u100 100),(R Z6998 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3575,Z7631,Z3575,Z3575⟩⟩,⟨⟨Z988,(R (R Z5810 u38 38) u102 102),Z988,Z988⟩,⟨(R Z2130 u97 97),(R Z6624 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2947 113),Z7121,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3810,Z7819,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R (R Z5955 u68 68) u70 70),Z1064,Z1064⟩,⟨Z2167,Z6692,Z2167,Z2167⟩,⟨Z3012,(R Z7150 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),Z5087,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R Z6099 u70 70),Z1277,Z1277⟩,⟨Z2355,(R (R Z6791 u68 68) u118 118),Z2355,Z2355⟩,⟨Z3195,(R Z7272 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5313 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6242,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6898 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7516 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2016,Z6538,Z2016,Z2016⟩,⟨(R Z2778 u38 38),(R (R Z7034 u70 70) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,Z7684,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z4769,(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1088,(R Z5990 u68 68),Z1088,Z1088⟩,⟨Z2189,(R (R Z6719 u68 68) u70 70),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z7172 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5173,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z6132,Z1382,Z1382⟩,⟨Z2386,(R Z6821 u68 68),Z2386,Z2386⟩,⟨(R Z3228 u118 118),(R Z7310 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z691,(R (R Z5354 u38 38) u102 102),Z691,Z691⟩,⟨Z1765,Z6318,Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,(R Z7535 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z951,(R (R Z5619 u38 38) u102 102),Z951,Z951⟩,⟨(R u36 Z2049 36),Z6568,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2852 127),Z7058,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,Z7756,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4799 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1130,(R Z6016 u68 68),Z1130,Z1130⟩,⟨(R u108 Z2274 108),(R Z6738 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3100 108),(R (R Z7204 u82 82) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5208 u26 26) u90 90),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1452,(R Z6162 u118 118),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6850 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7401 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u70 70),Z5411,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u36 Z1824 36),(R Z6374 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2669,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2669,Z2669⟩,⟨Z3498,(R Z7556 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z976,(R (R Z5796 u38 38) u102 102),Z976,Z976⟩,⟨Z2089,(R Z6596 u118 118),Z2089,Z2089⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7094 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3756,(R Z7796 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z4840 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u32 Z1190 32),(R (R Z6047 u70 70) u88 88),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2328,(R (R Z6756 u68 68) u82 82),Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z7242 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5277 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1503 32),(R Z6199 u82 82),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2511 49),(R Z6878 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7498 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5477 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,Z6418,Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R Z7008 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7637,Z3589,Z3589⟩⟩,⟨⟨Z1005,(R (R Z5814 u38 38) u102 102),Z1005,Z1005⟩,⟨(R Z2135 u97 97),Z6639,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2956 113),Z7128,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3817,Z7829,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R Z1074 u81 81),(R Z5960 u68 68),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2171,(R Z6702 u118 118),Z2171,Z2171⟩,⟨(R Z3016 u90 90),Z7155,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z366,(R (R Z5107 u26 26) u90 90),Z366,Z366⟩,⟨(R (R Z1286 u81 81) u90 90),Z6106,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2364,(R (R Z6796 u68 68) u88 88),Z2364,Z2364⟩,⟨Z3201,(R Z7277 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z5326,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6256,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2549 49),(R (R Z6902 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3342,(R Z7521 u88 88),Z3342,Z3342⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2027,Z6544,Z2027,Z2027⟩,⟨(R u63 Z2814 63),(R Z7040 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,(R Z7721 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4777,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1092,(R Z5995 u68 68),Z1092,Z1092⟩,⟨(R Z2212 u44 44),(R (R Z6724 u68 68) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7181 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z6138,Z1392,Z1392⟩,⟨(R Z2395 u102 102),(R Z6828 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3238 63),Z7331,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z703,(R (R Z5384 u38 38) u102 102),Z703,Z703⟩,⟨Z1785,Z6340,Z1785,Z1785⟩,⟨(R u113 Z2632 113),(R Z6939 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7539 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z961,Z5636,Z961,Z961⟩,⟨Z2065,Z6575,Z2065,Z2065⟩,⟨Z2870,Z7071,Z2870,Z2870⟩,⟨Z3716,(R Z7766 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4813 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z6022 u68 68) u118 118),Z1168,Z1168⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6742 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3108,(R (R Z7208 u82 82) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z484 u26 26),Z5218,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1478,Z6168,Z1478,Z1478⟩,⟨(R Z2475 u44 44),(R Z6855 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3258 127),(R Z7408 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5417,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1831 36),(R Z6380 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2684,(R Z6973 u70 70),Z2684,Z2684⟩,⟨Z3524,(R (R Z7564 u88 88) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z980,(R (R Z5800 u38 38) u102 102),Z980,Z980⟩,⟨(R Z2104 u33 33),Z6603,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2920 49),Z7110,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3761,Z7805,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z4871 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1196 32),(R Z6062 u70 70),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2339,(R (R Z6761 u68 68) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7251 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5282 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1515 32),(R Z6204 u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6882 u68 68),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3291 127),(R Z7502 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5491,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6444 u118 118),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),(R Z7016 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7646,Z3614,Z3614⟩⟩,⟨⟨(R (R Z1020 u68 68) u82 82),Z5838,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z2143,(R Z6647 u118 118),Z2143,Z2143⟩,⟨Z2977,Z7136,Z2977,Z2977⟩,⟨Z3829,(R Z7838 u118 118),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R Z7849 u118 118),(R u1 Z8 1)⟩,⟨(R Z1046 u17 17),Z5849,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2154,Z6663,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z7142,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4876,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1202 32),(R Z6070 u70 70),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2345,(R Z6769 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z7262 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5289,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1546,(R Z6220 u82 82),Z1546,Z1546⟩,⟨(R u113 Z2531 113),(R Z6890 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7508 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5517 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,Z6460,Z2004,Z2004⟩,⟨(R Z2750 u118 118),(R Z7023 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3619,Z7653,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1080,(R Z5970 u68 68),Z1080,Z1080⟩,⟨(R u108 Z2176 108),Z6708,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3035 63),(R Z7161 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R Z5158 u38 38) u102 102),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1345,(R Z6115 u88 88),Z1345,Z1345⟩,⟨(R Z2374 u38 38),(R (R Z6802 u68 68) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3216,(R Z7287 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z669,(R (R Z5333 u26 26) u90 90),Z669,Z669⟩,⟨Z1712,(R Z6286 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3376,(R Z7527 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z922,(R (R Z5568 u26 26) u90 90),Z922,Z922⟩,⟨(R u36 Z2036 36),Z6558,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2837 127),(R Z7046 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,Z7735,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4785 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6003 u68 68),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u108 Z2223 108),(R (R Z6730 u68 68) u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R Z7193 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z5200,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1412 32),Z6147,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2400 u102 102),(R Z6841 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7361,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z713,(R (R Z5389 u38 38) u102 102),Z713,Z713⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6360 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2645,(R (R Z6948 u70 70) u88 88),Z2645,Z2645⟩,⟨Z3465,(R Z7548 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5789 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6587,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2883,(R Z7086 u88 88),Z2883,Z2883⟩,⟨Z3735,Z7779,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4820 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z6028 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R (R Z6748 u68 68) u82 82),Z2300,Z2300⟩,⟨(R u108 Z3114 108),(R (R Z7214 u82 82) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5229 u26 26) u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1491,(R (R Z6180 u82 82) u88 88),Z1491,Z1491⟩,⟨(R u108 Z2492 108),(R Z6865 u68 68),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3264,(R Z7472 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5424 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R Z6392 u88 88),Z1885,Z1885⟩,⟨(R Z2696 u100 100),(R (R Z6990 u70 70) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3553,Z7604,Z3553,Z3553⟩⟩,⟨⟨Z985,(R (R Z5805 u38 38) u102 102),Z985,Z985⟩,⟨Z2110,Z6619,Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z7118,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,Z7814,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,Z5931,Z1053,Z1053⟩,⟨(R u108 Z2164 108),Z6671,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3002,Z7146,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5079 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6088 u70 70),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2351,(R (R Z6777 u68 68) u118 118),Z2351,Z2351⟩,⟨Z3183,(R Z7268 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5296,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1550 u96 96),(R (R Z6228 u82 82) u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2542 49),(R Z6894 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7512 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2010,Z6534,Z2010,Z2010⟩,⟨Z2775,(R Z7031 u70 70),Z2775,Z2775⟩,⟨Z3637,Z7670,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4759 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1085,(R Z5982 u68 68),Z1085,Z1085⟩,⟨Z2181,(R (R Z6715 u68 68) u70 70),Z2181,Z2181⟩,⟨(R u127 Z3049 127),Z7169,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z5163 u38 38) u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1371,Z6124,Z1371,Z1371⟩,⟨Z2380,(R Z6817 u68 68),Z2380,Z2380⟩,⟨(R Z3225 u118 118),(R Z7291 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z688,(R (R Z5339 u26 26) u90 90),Z688,Z688⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6296 u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R (R Z6913 u70 70) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7531 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z948,(R (R Z5583 u26 26) u90 90),Z948,Z948⟩,⟨Z2040,(R Z6563 u118 118),Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R (R Z7051 u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3694,Z7740,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4795,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R Z6008 u68 68),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨(R u108 Z2269 108),(R Z6735 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3096 u44 44),(R (R Z7200 u82 82) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z5205,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1440 76),Z6158,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6846 u68 68) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7395 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z720,Z5405,Z720,Z720⟩,⟨(R u36 Z1819 36),(R Z6368 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2664 36),(R (R Z6953 u70 70) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3493,(R Z7553 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z973,(R (R Z5793 u38 38) u102 102),Z973,Z973⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,⟨(R Z2906 u118 118),(R Z7091 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3746,Z7793,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4825 u26 26) u90 90),Z268,Z268⟩,⟨(R u32 Z1187 32),(R (R Z6036 u70 70) u82 82),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2319,(R (R Z6752 u68 68) u82 82),Z2319,Z2319⟩,⟨Z3119,(R Z7231 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5238 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,(R Z6195 u82 82),Z1499,Z1499⟩,⟨Z2504,(R Z6871 u68 68),Z2504,Z2504⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7491 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5430 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6399 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2700,(R (R Z6999 u70 70) u118 118),Z2700,Z2700⟩,⟨Z3578,(R Z7632 u118 118),Z3578,Z3578⟩⟩,⟨⟨Z989,(R (R Z5811 u38 38) u102 102),Z989,Z989⟩,⟨(R Z2131 u97 97),Z6628,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2952 113),Z7124,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,Z7820,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u81 81),(R (R Z5956 u68 68) u70 70),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2168,(R Z6695 u118 118),Z2168,Z2168⟩,⟨(R Z3013 u90 90),Z7151,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z349,(R (R Z5088 u26 26) u90 90),Z349,Z349⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6100 u70 70),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2358,(R (R Z6793 u68 68) u88 88),Z2358,Z2358⟩,⟨Z3196,(R Z7274 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5318 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6246,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7518 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2019,Z6539,Z2019,Z2019⟩,⟨(R Z2779 u38 38),(R Z7035 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3649,Z7696,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4770 u26 26) u90 90),Z88,Z88⟩,⟨Z1089,(R Z5991 u68 68),Z1089,Z1089⟩,⟨Z2203,(R (R Z6721 u68 68) u70 70),Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5174,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z6134,Z1388,Z1388⟩,⟨Z2387,(R Z6822 u68 68),Z2387,Z2387⟩,⟨(R Z3229 u118 118),(R Z7313 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z693,Z5362,Z693,Z693⟩,⟨(R u36 Z1770 36),Z6327,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),(R Z6929 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z7536 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z952,(R (R Z5621 u38 38) u102 102),Z952,Z952⟩,⟨Z2050,Z6570,Z2050,Z2050⟩,⟨Z2855,Z7062,Z2855,Z2855⟩,⟨Z3703,Z7758,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4804 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1153 u31 31),(R Z6018 u68 68),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6739 u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7205 u82 82) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5213 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1464,(R Z6163 u118 118),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6852 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7402 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5412,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1825 36),(R Z6375 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2678,(R (R Z6958 u70 70) u88 88),Z2678,Z2678⟩,⟨Z3510,(R Z7561 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z977,(R (R Z5797 u38 38) u102 102),Z977,Z977⟩,⟨Z2095,Z6598,Z2095,Z2095⟩,⟨(R Z2910 u88 88),(R Z7105 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3758,Z7797,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4868 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 Z1191 32),(R Z6050 u70 70),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2329,(R (R Z6757 u68 68) u82 82),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z7244 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5278 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1504 32),(R Z6200 u82 82),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2514 49),(R (R Z6879 u68 68) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R (R Z7499 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5478 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6428,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),(R Z7010 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7639,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5816 u38 38) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2136,Z6640,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z7131,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3823,Z7831,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u81 81),(R (R Z5962 u68 68) u82 82),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2172,(R Z6703 u118 118),Z2172,Z2172⟩,⟨(R Z3017 u90 90),(R Z7156 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z369,(R (R Z5108 u26 26) u90 90),Z369,Z369⟩,⟨(R Z1287 u81 81),Z6108,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2367,(R (R Z6797 u68 68) u88 88),Z2367,Z2367⟩,⟨Z3209,(R Z7279 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5327 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6264,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2550 49),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3345,(R Z7522 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R Z887 u17 17),(R (R Z5559 u26 26) u90 90),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2028,Z6547,Z2028,Z2028⟩,⟨(R u63 Z2815 63),(R Z7042 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3666,Z7722,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4780,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1093,(R Z5996 u68 68),Z1093,Z1093⟩,⟨(R Z2214 u44 44),(R (R Z6725 u68 68) u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,(R Z7184 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),Z5189,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z6139,Z1393,Z1393⟩,⟨(R Z2396 u102 102),(R Z6833 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3239 63),Z7336,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,(R (R Z5385 u38 38) u102 102),Z704,Z704⟩,⟨(R Z1791 u33 33),(R Z6344 u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2633 113),(R (R Z6944 u70 70) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R Z7540 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z964 u81 81),(R (R Z5673 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2066,Z6578,Z2066,Z2066⟩,⟨Z2871,(R Z7080 u118 118),Z2871,Z2871⟩,⟨Z3718,Z7767,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4814 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z6023 u68 68) u118 118),Z1171,Z1171⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6744 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u108 Z3109 108),(R (R Z7209 u82 82) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5219,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1480,(R Z6170 u82 82),Z1480,Z1480⟩,⟨(R Z2477 u44 44),(R Z6857 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3259 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5418 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1834 36),(R Z6386 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2686,(R Z6975 u70 70),Z2686,Z2686⟩,⟨Z3536,(R Z7565 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z981,(R (R Z5801 u38 38) u102 102),Z981,Z981⟩,⟨(R Z2105 u33 33),Z6607,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2921 49),Z7112,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,(R Z7806 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z4872 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1197 32),(R Z6063 u70 70),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2341,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R Z7253 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5283 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1516 32),(R Z6207 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2525 113),(R (R Z6883 u68 68) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7503 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5497,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1923 u97 97),Z6446,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2739 113),(R Z7018 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z7648,Z3615,Z3615⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z5839,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2144,(R Z6648 u118 118),Z2144,Z2144⟩,⟨Z2986,Z7137,Z2986,Z2986⟩,⟨Z3830,Z7839,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,Z7850,(R u1 Z9 1)⟩,⟨(R Z1048 u17 17),Z5865,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2155,Z6664,Z2155,Z2155⟩,⟨(R Z2991 u26 26),(R Z7143 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4886,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1205,(R Z6075 u70 70),Z1205,Z1205⟩,⟨Z2347,(R Z6772 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z5292,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6222 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6891 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),(R Z7509 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2006,Z6484,Z2006,Z2006⟩,⟨Z2755,(R Z7024 u70 70),Z2755,Z2755⟩,⟨Z3620,Z7657,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,(R (R Z5974 u68 68) u88 88),Z1081,Z1081⟩,⟨(R u108 Z2177 108),(R Z6712 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3036 63),Z7162,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z5159 u38 38) u102 102),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R Z1364 u31 31),(R Z6116 u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2375,(R (R Z6803 u68 68) u88 88),Z2375,Z2375⟩,⟨Z3219,(R (R Z7288 u82 82) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z671,(R (R Z5335 u26 26) u90 90),Z671,Z671⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6288 u118 118),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2594,(R (R Z6909 u70 70) u82 82),Z2594,Z2594⟩,⟨Z3378,(R Z7528 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z936,(R (R Z5569 u26 26) u90 90),Z936,Z936⟩,⟨(R u36 Z2037 36),Z6559,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2840 127),(R Z7047 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,Z7737,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4790 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6004 u68 68),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2224 108),(R (R Z6731 u68 68) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3092 u44 44),(R Z7195 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z5201,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6148,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2401,(R Z6842 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7387,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,Z5393,Z716,Z716⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6362 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2647,(R (R Z6949 u70 70) u88 88),Z2647,Z2647⟩,⟨Z3488,(R Z7549 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z970,(R (R Z5790 u38 38) u102 102),Z970,Z970⟩,⟨(R Z2080 u102 102),Z6588,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2884,(R Z7087 u88 88),Z2884,Z2884⟩,⟨Z3739,Z7783,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4821 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R Z6030 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,(R (R Z6749 u68 68) u82 82),Z2303,Z2303⟩,⟨Z3115,(R Z7226 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5231 u26 26) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1492,(R Z6184 u82 82),Z1492,Z1492⟩,⟨(R u108 Z2493 108),(R Z6866 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3265 63),(R Z7477 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5425 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6394 u88 88) u118 118),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2697 u100 100),(R Z6991 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3557,Z7611,Z3557,Z3557⟩⟩,⟨⟨Z986,(R (R Z5806 u38 38) u102 102),Z986,Z986⟩,⟨Z2115,Z6620,Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z7119,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,Z7816,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,Z5943,Z1057,Z1057⟩,⟨(R u108 Z2165 108),Z6690,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3003,Z7148,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z343 79),Z5083,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R Z6090 u70 70),Z1273,Z1273⟩,⟨Z2352,(R (R Z6779 u68 68) u88 88),Z2352,Z2352⟩,⟨Z3189,(R (R Z7270 u82 82) u118 118),Z3189,Z3189⟩⟩,⟨⟨Z618,Z5297,Z618,Z618⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6232 u82 82),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R Z6895 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z7513 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2013,Z6535,Z2013,Z2013⟩,⟨(R Z2776 u38 38),(R (R Z7032 u70 70) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,Z7674,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,(R Z5984 u68 68),Z1086,Z1086⟩,⟨Z2182,(R (R Z6716 u68 68) u70 70),Z2182,Z2182⟩,⟨(R u127 Z3050 127),(R Z7170 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z5164 u38 38) u102 102),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1375,Z6128,Z1375,Z1375⟩,⟨Z2381,(R Z6819 u68 68),Z2381,Z2381⟩,⟨Z3226,(R (R Z7292 u82 82) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z689,(R (R Z5343 u38 38) u102 102),Z689,Z689⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6310,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2598 49),(R (R Z6914 u70 70) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7532 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z949,(R (R Z5585 u26 26) u90 90),Z949,Z949⟩,⟨(R u36 Z2047 36),(R Z6564 u118 118),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2849 127),(R Z7052 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,Z7751,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4796,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z6014 u68 68),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2271 108),(R Z6736 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3097 u44 44),(R (R Z7202 u82 82) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z455,Z5206,Z455,Z455⟩,⟨(R (R Z1442 u90 90) u96 96),Z6159,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6847 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7399 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z721 u70 70),Z5408,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u36 Z1821 36),(R Z6370 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2666 36),(R (R Z6955 u70 70) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3495,(R Z7554 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z974,(R (R Z5794 u38 38) u102 102),Z974,Z974⟩,⟨Z2084,(R Z6594 u118 118),Z2084,Z2084⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7092 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3747,(R Z7794 u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4829 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1188,(R Z6042 u70 70),Z1188,Z1188⟩,⟨Z2326,(R (R Z6754 u68 68) u82 82),Z2326,Z2326⟩,⟨Z3124,(R Z7235 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),Z5240,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1500,(R Z6196 u82 82),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z6872 u68 68) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7494 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5441,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1897 u33 33),(R Z6400 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2701 49),(R Z7006 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3582,Z7633,Z3582,Z3582⟩⟩,⟨⟨Z990,(R (R Z5812 u38 38) u102 102),Z990,Z990⟩,⟨(R Z2133 u97 97),Z6631,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2953 113),Z7125,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3814,(R Z7821 u118 118),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u81 81),(R Z5958 u68 68),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2169,(R Z6696 u118 118),Z2169,Z2169⟩,⟨(R Z3014 u90 90),Z7152,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z353,(R (R Z5103 u26 26) u90 90),Z353,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6103 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2360,(R (R Z6794 u68 68) u88 88),Z2360,Z2360⟩,⟨Z3197,(R Z7275 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),Z5323,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1617 32),Z6254,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2547 49),(R Z6900 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7519 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2024,Z6540,Z2024,Z2024⟩,⟨Z2806,(R (R Z7036 u70 70) u118 118),Z2806,Z2806⟩,⟨Z3658,Z7704,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4775 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1090,(R Z5992 u68 68),Z1090,Z1090⟩,⟨Z2204,(R (R Z6722 u68 68) u70 70),Z2204,Z2204⟩,⟨(R u127 Z3061 127),(R Z7176 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),Z5177,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1389,Z6135,Z1389,Z1389⟩,⟨Z2390,(R Z6826 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R Z7316 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,(R (R Z5382 u38 38) u102 102),Z694,Z694⟩,⟨(R u36 Z1774 36),Z6336,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2623 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R (R Z7537 u88 88) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z953,(R (R Z5622 u38 38) u102 102),Z953,Z953⟩,⟨(R Z2054 u38 38),Z6571,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2859,(R Z7066 u118 118),Z2859,Z2859⟩,⟨Z3704,Z7763,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4806,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u31 31),(R Z6019 u68 68),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6740 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3106,(R (R Z7206 u82 82) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5214,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1470 u31 31),(R Z6164 u118 118),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6853 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7404 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5414,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1828 36),(R Z6378 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2680,(R Z6970 u70 70),Z2680,Z2680⟩,⟨Z3517,(R (R Z7562 u88 88) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z978,(R (R Z5798 u38 38) u102 102),Z978,Z978⟩,⟨Z2096,Z6599,Z2096,Z2096⟩,⟨(R (R Z2911 u88 88) u118 118),Z7106,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3759,Z7802,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z4869 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1192,(R Z6054 u70 70),Z1192,Z1192⟩,⟨Z2330,(R (R Z6758 u68 68) u82 82),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5280 u38 38) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,(R Z6202 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z6880 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7500 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5480 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6436,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2712 49),(R Z7013 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,Z7643,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5820,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2141,Z6643,Z2141,Z2141⟩,⟨Z2961,Z7133,Z2961,Z2961⟩,⟨Z3826,(R Z7832 u118 118),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5963 u68 68) u82 82),Z1076,Z1076⟩,⟨(R u108 Z2173 108),(R Z6704 u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3023 63),Z7157,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z372,(R (R Z5109 u26 26) u90 90),Z372,Z372⟩,⟨Z1341,Z6111,Z1341,Z1341⟩,⟨(R Z2369 u38 38),(R (R Z6798 u68 68) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,(R Z7280 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5328 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6270,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2551 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z7523 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5560 u26 26) u90 90),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2029,Z6548,Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R Z7043 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3668,(R Z7728 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4781,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1094,(R Z5998 u68 68),Z1094,Z1094⟩,⟨(R u108 Z2217 108),(R (R Z6727 u68 68) u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,(R Z7185 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z5193,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z6140,Z1394,Z1394⟩,⟨Z2397,(R Z6835 u68 68),Z2397,Z2397⟩,⟨(R u63 Z3241 63),Z7340,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,(R (R Z5386 u38 38) u102 102),Z707,Z707⟩,⟨Z1808,(R Z6350 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6945 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7542 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z5674 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2076,Z6579,Z2076,Z2076⟩,⟨Z2872,(R Z7083 u88 88),Z2872,Z2872⟩,⟨Z3719,(R Z7768 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z6024 u68 68) u118 118),Z1174,Z1174⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6745 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u108 Z3111 108),(R (R Z7211 u82 82) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5222 u26 26) u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1481,(R Z6175 u82 82),Z1481,Z1481⟩,⟨Z2478,(R (R Z6861 u68 68) u118 118),Z2478,Z2478⟩,⟨(R u127 Z3260 127),Z7422,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5419 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1837 36),(R Z6387 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2688,(R (R Z6980 u70 70) u118 118),Z2688,Z2688⟩,⟨Z3538,(R (R Z7566 u88 88) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z982,(R (R Z5802 u38 38) u102 102),Z982,Z982⟩,⟨(R Z2107 u33 33),Z6608,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2926 49),Z7114,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3763,Z7807,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z4873 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u32 Z1199 32),(R Z6064 u70 70),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2342,(R (R Z6763 u68 68) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7254 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5284 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1534,(R Z6211 u82 82),Z1534,Z1534⟩,⟨(R u113 Z2526 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7504 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6454,Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R Z7019 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7649,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5843,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2145,Z6659,Z2145,Z2145⟩,⟨(R Z2987 u26 26),Z7138,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3831,(R Z7840 u118 118),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27529 ok27529)
