import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663873040) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 8265123247394833252438) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 7674692286165279014920) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 127550597431364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10470162570) (lf 1008926169741606936) (lf 10470162570) (lf 10470162570)) (node (lf 11363716799950966136882) (lf 1004400584578973734) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057749) (lf 909808493555908628) (lf 68725987057749) (lf 68725987057749)) (lf 17249050873)) (node (node (lf 116558702747794) (lf 1134999473396187176) (lf 116558702747794) (lf 116558702747794)) (node (lf 138551150084252) (lf 1004418177973239864) (lf 138551150084252) (lf 138551150084252)) (node (lf 7315693637) (lf 1098971775352274986) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 1319063) (lf 1135030259721961524) (lf 1319063) (lf 1319063)) (node (lf 7315628107) (lf 1098993765584724050) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 7305757431078695960632) (lf 16577896691) (lf 16577896691)) (lf 3244397))) (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422538) (lf 74773166424072) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295916693) (lf 8560199052099731406856) (lf 14295916693) (lf 14295916693)) (node (lf 68727329366077) (lf 9003002010946742485066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892968591) (lf 10469572636) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 91266713640998) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 990873289130475540) (lf 123709890928797) (lf 123709890928797)) (lf 3375377)) (node (node (lf 10330320810210796666888) (lf 119858310889516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630279) (lf 111057050353732) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 103358656905264) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 6509830169) (lf 138550948364346) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967751) (lf 666607516205088776) (lf 131405666967751) (lf 131405666967751)) (node (lf 112434528969722038816768052) (lf 8117459206319666413624) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3391869))) (node (node (node (lf 40133852209159) (lf 10469212184) (lf 40133852209159) (lf 40133852209159)) (node (lf 1071961176664260750) (lf 1098983321566609416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101255893) (lf 9002776801278559600660) (lf 15101255893) (lf 15101255893)) (lf 1153060609606975676)) (node (node (lf 14027071633) (lf 9298167905236374257692) (lf 14027071633) (lf 14027071633)) (node (lf 16644513960) (lf 105015977410608) (lf 16644513960) (lf 16644513960)) (node (lf 1827023) (lf 8560090982201348735014) (lf 1827023) (lf 1827023)) (lf 3440925)) (node (node (lf 12550627467) (lf 6863008546213539004462) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 909835982755938374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 909835981346619440) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523123217) (lf 747672312182259720) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147507) (lf 1044936275868319800) (lf 8121147507) (lf 8121147507)) (lf 107212853280796))) (node (node (node (lf 1138699) (lf 138546787024920) (lf 1138699) (lf 1138699)) (node (lf 102266796662930) (lf 1004411578487455764) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003407855819) (lf 7453313349478921994260) (lf 138003407855819) (lf 138003407855819)) (lf 2105567)) (node (node (lf 14161436819) (lf 92363808997416) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 1004403883919212594) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 1044928579018031146) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 12684894365) (lf 8265123225404600696878) (lf 12684894365) (lf 12684894365)) (node (lf 7181295691) (lf 1044946177043005514) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 134148204101680) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 31338833174537) (lf 1008923970718318664) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 990866690986606600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515496) (lf 990895279363031100) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 12482797626)))) (node (node (node (node (lf 155659) (lf 7895909104260166680592) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 9298276025712291807322) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 9002857859474782650376) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 8117477228414757322822) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 756690504137375772) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1004406082137194534) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 81371108769812) (lf 8389369941) (lf 8389369941)) (lf 17249018081)) (node (node (lf 1237015) (lf 9298275998224501112872) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1098983324787834936) (lf 1564859) (lf 1564859)) (node (lf 2007269) (lf 1044932977064558640) (lf 2007269) (lf 2007269)) (lf 3350935)) (node (node (lf 1269903) (lf 116560447045686) (lf 1269903) (lf 1269903)) (node (lf 7315628101) (lf 1098999268176199772) (lf 7315628101) (lf 7315628101)) (node (lf 16577880275) (lf 8560136028093227171896) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 927820693310603280) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 74773166587912) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832803989) (lf 9003001974662858768392) (lf 14832803989) (lf 14832803989)) (node (lf 114852675792889672658419772) (lf 9003056058540317540434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26940249612297) (lf 119857237147676) (lf 26940249612297) (lf 26940249612297)) (node (lf 31339772715033) (lf 860290894329774122) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008927827197329564) (lf 765703199339659302) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3293461)) (node (node (lf 10330428900450345582600) (lf 927836086473392172) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 56630687899719) (lf 115455096930372) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 990895278289027120) (lf 66527500754985) (lf 66527500754985)) (lf 3244363)) (node (node (lf 15100813457) (lf 14630469704) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 8117233999950018412552) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576213) (lf 8117477220718175928376) (lf 139104664576213) (lf 139104664576213)) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 92363808899096) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189333009) (lf 747678908379611156) (lf 26941189333009) (lf 26941189333009)) (node (lf 15034138836) (lf 945837291111579668) (lf 15034138836) (lf 15034138836)) (lf 1153060609204125884)) (node (node (lf 1812111379) (lf 6862963506918730334248) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 108858027065392) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 8560136018197622521894) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359007)) (node (node (lf 1286173) (lf 11677532206) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1004418178912763974) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 936859778536783920) (lf 16846250155) (lf 16846250155)) (lf 3342675)) (node (node (lf 96218610196615) (lf 138552827412566) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223377) (lf 6936741458422261956616) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 936852081955340348) (lf 7986667575) (lf 7986667575)) (lf 774711497837576227))) (node (node (node (lf 1269899) (lf 13825064984) (lf 1269899) (lf 1269899)) (node (lf 1089973376620322962) (lf 945837291984273428) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675162) (lf 8560117993903508357140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056415)) (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570810925) (lf 990889780932476978) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 7674674290458467172394) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 121508719730837) (lf 1135009369000722484) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410416439435) (lf 1098989367538212938) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 936846584397201458) (lf 16040714415) (lf 16040714415)) (lf 3473761)) (node (node (lf 57727649128457) (lf 1135030259721961544) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953392339) (lf 8560090965708674318344) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710125199416) (lf 990900775847247940) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1597512)))) (node (node (node (node (lf 1597575) (lf 7895990169053459496976) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 115461539487826) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995510293) (lf 1044909887320522760) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 9003002008747719229510) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 94568469331996) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 909818390569893926) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983196) (lf 8117477200926966628372) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3227907)) (node (node (lf 12282159251) (lf 954857684640104492) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 103360468910140) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 101159633616944) (lf 7986798631) (lf 7986798631)) (lf 3227973)) (node (node (lf 1826967) (lf 138550679928886) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 1099005865245966440) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 909828284765208632) (lf 16309182643) (lf 16309182643)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 7896161305839299887120) (lf 11208351879) (lf 11208351879)) (node (lf 12684992683) (lf 1004413776705437704) (lf 12684992683) (lf 12684992683)) (node (lf 12618104422856248672278) (lf 747678905225494548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 114852675792886373586534460)) (node (node (lf 10035389090457605750792) (lf 963856087936204828) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279119913) (lf 909820589593149482) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 828753594659766310) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 6107389979) (lf 8265069181109560524844) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 127556167467076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 108856349327408) (lf 16712016103) (lf 16712016103)) (lf 3359055)) (node (node (lf 417827) (lf 116562057658446) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 747672308155727880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664461525) (lf 8560226100085774745656) (lf 139104664461525) (lf 139104664461525)) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 1134999473395925016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1369121227708629008) (lf 105013292957716) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16644833492) (lf 1098959680723877908) (lf 16644833492) (lf 16644833492)) (lf 1056863)) (node (node (lf 10134659219) (lf 7895981175048344272936) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 120952655151152) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 1044926379994939430) (lf 17248821469) (lf 17248821469)) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 119858445107246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874309) (lf 1098987168514957382) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389500973) (lf 114356457701424) (lf 8389500973) (lf 8389500973)) (lf 3539285)) (node (node (lf 819750800968704134) (lf 136354475212896) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123709085573265) (lf 801715503818473480) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130743) (lf 7674737350748855124028) (lf 16712130743) (lf 16712130743)) (lf 13087604776))) (node (node (node (lf 11476885643) (lf 15033171992) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 105013293449236) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321755) (lf 7305757411287486660628) (lf 6510321755) (lf 6510321755)) (lf 2023615)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (node (lf 11658900734476825231388) (lf 105015709040696) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925315) (lf 7674692304856976687146) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 270359) (lf 14362001460) (lf 270359) (lf 270359)) (node (lf 1053955576127045770) (lf 1044949469739343952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15973810384) (lf 8560199075189475590194) (lf 15973810384) (lf 15973810384)) (lf 3162467)) (node (node (lf 11342766217) (lf 8265105228598277226574) (lf 11342766217) (lf 11342766217)) (node (lf 133605361377491) (lf 7305739390291907379208) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456441) (lf 990902974870536260) (lf 136905775456441) (lf 136905775456441)) (lf 14631329882)))) (node (node (node (node (lf 106662426919046) (lf 9664266256) (lf 106662426919046) (lf 106662426919046)) (node (lf 837765199746654346) (lf 1004384089891045384) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308438262509879316) (lf 891787500258377736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846119099) (lf 8560226109981379395658) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 85766739230748) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 990896932522786854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766869) (lf 9002947938064399990804) (lf 139103053766869) (lf 139103053766869)) (lf 3350935)) (node (node (lf 14429905047) (lf 11543314476) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 103361341546556) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 990893079265738800) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 2214830105) (lf 116560715481146) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 6124985639985762959368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 1044936275599589432) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 9150548910053085855760) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 1044909887320743944) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134423) (lf 8560036929110215540756) (lf 14430134423) (lf 14430134423)) (lf 141304224719069)) (node (node (lf 9731956873) (lf 8265096193911231774748) (lf 9731956873) (lf 9731956873)) (node (lf 12416630952) (lf 105014769844266) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 945847186716229670) (lf 778319) (lf 778319)) (lf 3244315)) (node (node (lf 12550643867) (lf 11677368366) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 14966161476) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712016041) (lf 120952453627952) (lf 16712016041) (lf 16712016041)) (lf 3490127)) (node (node (lf 15302230184) (lf 136353267253326) (lf 15302230184) (lf 15302230184)) (node (lf 5436465225) (lf 7453232278088559411208) (lf 5436465225) (lf 5436465225)) (node (lf 1117027414004498644) (lf 9002956965054864048184) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107212852920344))) (node (node (node (lf 9664798854) (lf 11677319192) (lf 9664798854) (lf 9664798854)) (node (lf 102816619585683) (lf 860290892853379092) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 9002812830075578630164) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950)) (node (node (lf 12013723795) (lf 9297933724652820332584) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 134153237332016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005126304) (lf 8560280133385698639910) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424553)) (node (node (lf 10537361557) (lf 1008901980485648430) (lf 10537361557) (lf 10537361557)) (node (lf 12101532530700077023240) (lf 945866978798223434) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1958123) (lf 120953527566384) (lf 1958123) (lf 1958123)) (lf 3359067)) (node (node (lf 1035927981531652230) (lf 1008919572671742024) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 891787497708060680) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8560199080687033729084) (lf 16577781943) (lf 16577781943)) (lf 13087653934))) (node (node (node (lf 11611021451) (lf 117653516124184) (lf 11611021451) (lf 11611021451)) (node (lf 64325524332597) (lf 860280998456541222) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369947) (lf 8560136008302017871892) (lf 8389369947) (lf 8389369947)) (lf 2105473)) (node (node (lf 83418980840616371454885892) (lf 138549740404776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100905906333) (lf 1004411580903374904) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315726437) (lf 93465736675370) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 188431) (lf 16912449588) (lf 188431) (lf 188431)) (node (lf 6241787979) (lf 990907373118521426) (lf 6241787979) (lf 6241787979)) (node (lf 1990771) (lf 9003001997752602951730) (lf 1990771) (lf 1990771)) (lf 3211625)) (node (node (lf 128104447402121) (lf 9150593980134220103758) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 9002839845076273135624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114409) (lf 1044950569250865220) (lf 16712114409) (lf 16712114409)) (lf 113262784528456))))) (node (node (node (node (node (lf 155653) (lf 963849490866044944) (lf 155653) (lf 155653)) (node (lf 1044936279962468488) (lf 9298167937122211463254) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 8117414143935113560072) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 1099005860212703300) (lf 8389615707) (lf 8389615707))) (node (node (lf 11543904394) (lf 6346436651858344083484) (lf 11543904394) (lf 11543904394)) (node (lf 11363716799950966136852) (lf 860288695038050342) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8389402717) (lf 945837291111743508) (lf 8389402717) (lf 8389402717)) (lf 2105597)) (node (node (lf 14228299922) (lf 9150539916047970631720) (lf 14228299922) (lf 14228299922)) (node (lf 516155) (lf 1044936275599810616) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 828760191729549360) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 1319055) (lf 102266795671606) (lf 1319055) (lf 1319055)) (node (lf 6241787973) (lf 1044956066809110620) (lf 6241787973) (lf 6241787973)) (node (lf 16846332147) (lf 7453331383668640809016) (lf 16846332147) (lf 16846332147)) (lf 3260781))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1004403881100640264) (lf 1417261) (lf 1417261)) (node (lf 134705007206611) (lf 936823496532164616) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329235005) (lf 9003056054142271029322) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7600842263877932630150) (lf 113260167282716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 1098983323579875366) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 9003001981259928535060) (lf 139103322218653) (lf 139103322218653)) (lf 3408145)) (node (node (lf 10330428900450345598996) (lf 123156845821996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 47834058006599) (lf 122609103093828) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 891816085010481200) (lf 16577781927) (lf 16577781927)) (lf 3375433)) (node (node (lf 6509830161) (lf 13825065032) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 7305577260705321746440) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434676543674628493180980) (lf 8560181064089500958776) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 774711497837576216) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664227982) (lf 1098953083654496264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868629) (lf 828743699055116308) (lf 16711868629) (lf 16711868629)) (lf 9445872513900345000124)) (node (node (lf 936836693155233928) (lf 6420241649148895789096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 12818350128) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9002812839971183280166) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 14698111115) (lf 100067235512366) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 936857580520210502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 936857579513495600) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 88859811084653856798556166) (lf 119861129461846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 9002758780282980319240) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 1098979471933669432) (lf 8121147479) (lf 8121147479)) (lf 927848736091652124))) (node (node (node (lf 5033385995) (lf 12214255640) (lf 5033385995) (lf 5033385995)) (node (lf 133053390700723) (lf 909808494965243924) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410684874907) (lf 7674674278363839266836) (lf 120410684874907) (lf 120410684874907)) (lf 2105535)) (node (node (lf 7748434236364146507923) (lf 954855485616848936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 105015306387506) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 7453286339975785627690) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 14832378013) (lf 12214255668) (lf 14832378013) (lf 14832378013)) (node (lf 7181393995) (lf 1044946171204460618) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 6936804531906789441586) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 57727112241161) (lf 1117010363385823304) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 1044909887320358920) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515448) (lf 1044938474891575356) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087752250)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368640737296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 9298276029010826690656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 936823494653018120) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 8560199086184591867974) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 7822176177757792567324) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 105014501081126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1098959680724041748) (lf 6241820701) (lf 6241820701)) (lf 2105569)) (node (node (lf 3691192343) (lf 95669054717996) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 1098979471933562936) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 97863783039024) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1564827) (lf 117659958689846) (lf 1564827) (lf 1564827)) (node (lf 1495245659191197764) (lf 1098999263142862940) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16577880243) (lf 846777892263657528) (lf 16577880243) (lf 16577880243)) (lf 3178869))) (node (node (node (lf 10134560903) (lf 1008885487811231760) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 122604673859592) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443416725) (lf 1044909887589253128) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658288700) (lf 1044956067077619804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44533509398537) (lf 123155772080156) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136297) (lf 105014769516586) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520860) (lf 6936741474914936373286) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326229)) (node (node (lf 1269787) (lf 1008900880974020652) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 120952655151172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 1044938474622779440) (lf 66527500509225) (lf 66527500509225)) (lf 3375437)) (node (node (lf 123156108116112) (lf 15033172040) (lf 123156108116112) (lf 123156108116112)) (node (lf 131405532717199) (lf 8559955857719852957704) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028069) (lf 8560199078488010473528) (lf 139104933028069) (lf 139104933028069)) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 927833887449874456) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055115281) (lf 1004393986301149204) (lf 26941055115281) (lf 26941055115281)) (node (lf 136354475983060) (lf 990873288056373268) (lf 136354475983060) (lf 136354475983060)) (lf 1056891)) (node (node (lf 3422724115) (lf 94569274638376) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 114355585286192) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 846767996659007526) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490079)) (node (node (lf 51131384569877) (lf 113261375242286) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729796874311) (lf 990900776048754758) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 990902974870536240) (lf 15772246187) (lf 15772246187)) (lf 3391829)) (node (node (lf 100616656707719) (lf 123159932829786) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750363153) (lf 7453250292487068925960) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130803) (lf 990895278289092668) (lf 16712130803) (lf 16712130803)) (lf 774711499381112872))) (node (node (node (lf 1400971) (lf 14227767320) (lf 1400971) (lf 1400971)) (node (lf 33538930286643) (lf 1004418175557320724) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029609626) (lf 828743702544842772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056383)) (node (node (lf 46731190542357) (lf 11274879016) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810909) (lf 1098983324385181746) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 828755797172748330) (lf 1990887) (lf 1990887)) (lf 3162419)) (node (node (lf 14832607389) (lf 589876) (lf 14832607389) (lf 14832607389)) (node (lf 129207314768011) (lf 945870277333106768) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040927441) (lf 1044932977064706098) (lf 16040927441) (lf 16040927441)) (lf 3490145)) (node (node (lf 57728185999369) (lf 7896161339924160348238) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 9002812823478508863496) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554793) (lf 108858899480644) (lf 136905775554793) (lf 136905775554793)) (lf 13826023502)))) (node (node (node (node (lf 1204363) (lf 9664102416) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 127556167467103) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045589) (lf 74774039003144) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 1044943972449714246) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 7822194192156302082076) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 936839988334166054) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890978005) (lf 8560199058696801173524) (lf 123709890978005) (lf 123709890978005)) (lf 3260675)) (node (node (lf 14429642899) (lf 100067101294636) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 891816086688284732) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 891813885987192880) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 1564815) (lf 8265069186607118663734) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 1099005860212703327) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 936849882932084792) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 9298113855443775946768) (lf 13355835527) (lf 13355835527)) (node (lf 1548461) (lf 936823495659749384) (lf 1548461) (lf 1548461)) (node (lf 12618104422856248573974) (lf 6936723450620822208532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139105067245789)) (node (node (lf 10035389090458612408334) (lf 1008892084880998428) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 66524279119897) (lf 936842187357421610) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 846767993437683750) (lf 794719) (lf 794719)) (lf 3473689)) (node (node (lf 85232590957988797898440714) (lf 8265105209906579554348) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821735768159698950) (lf 127550328922180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257833) (lf 111055641018416) (lf 15638257833) (lf 15638257833)) (lf 3408207)) (node (node (lf 15369347241) (lf 117661569302606) (lf 15369347241) (lf 15369347241)) (node (lf 8781650092566125265038) (lf 6789149491433807593480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040563618513108) (lf 936849884811231288) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878287698908119056))) (node (node (node (lf 79791760605869319544422404) (lf 11543085080) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 81370236190740) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 6789203541226405904404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007735)) (node (node (lf 10403094675) (lf 8043555127638289121320) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 127550328922160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 1098969576328691750) (lf 15101304993) (lf 15101304993)) (lf 3227943)) (node (node (lf 10478164998020239958042) (lf 123156980039726) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 44535120437257) (lf 1099000917913403462) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944845590572) (lf 1044950569250865200) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359063)) (node (node (lf 1035927981531660455) (lf 138553498501216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448465) (lf 828737101985349640) (lf 14027448465) (lf 14027448465)) (node (lf 16577880279) (lf 8560181066288524214332) (lf 16577880279) (lf 16577880279)) (lf 11543085091))) (node (node (node (lf 13624369291) (lf 16643981336) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 81371108990996) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 7453331363877431509012) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 83418980732527781374738436) (lf 119858042454056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399599773) (lf 101161445654584) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990851) (lf 8560136020396645777450) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 270351) (lf 14630469684) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 114356457824336) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17181819088) (lf 9002920932959310135346) (lf 17181819088) (lf 17181819088)) (lf 3195235)) (node (node (lf 15637749927) (lf 9150548944137946316878) (lf 15637749927) (lf 15637749927)) (node (lf 120410953375891) (lf 7674674271766769500168) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130745) (lf 1044946171204288580) (lf 16712130745) (lf 16712130745)) (lf 15033983072)))) (node (node (node (node (lf 1409359877) (lf 113259361976336) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064430763) (lf 860278797419986952) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12544308438262509764628) (lf 9002902895471056437256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298289549712696230074) (lf 8117513259410799607882) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 1008892084880834588) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 1044940128051331110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 8117513229723985657876) (lf 121510733455517) (lf 121510733455517)) (lf 3211529)) (node (node (lf 963870385950048390) (lf 113261241024556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 1098983325056270396) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1044936275599491120) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 2214830097) (lf 119859250413626) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 666607514862911496) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 101162318069816) (lf 66528305913909) (lf 66528305913909)) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 9298122862643030704144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 105012488142856) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650887) (lf 9002758786880050085908) (lf 16577650887) (lf 16577650887)) (lf 141304224522429)) (node (node (lf 14026940559) (lf 9298113862040845713436) (lf 14026940559) (lf 14026940559)) (node (lf 136351858475176) (lf 93465736896554) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 1044926379994775590) (lf 1843423) (lf 1843423)) (lf 3277083)) (node (node (lf 14698127515) (lf 95662343880750) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 134153237332036) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 127550328700976) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539279)) (node (node (lf 1867944) (lf 138552290541646) (lf 1867944) (lf 1867944)) (node (lf 6510223439) (lf 7748380183268449107976) (lf 6510223439) (lf 6510223439)) (node (lf 1135041812513980628) (lf 8560280143281303289912) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1597464))) (node (node (node (lf 92368641532038) (lf 95662343831576) (lf 92368641532038) (lf 92368641532038)) (node (lf 133603213631667) (lf 81370236354580) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 6936804515414115024916) (lf 138003542139083) (lf 138003542139083)) (lf 2105595)) (node (node (lf 14161207443) (lf 6862972514117985091624) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 134148203995184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 1044926380263669798) (lf 942181) (lf 942181)) (lf 3162411)) (node (node (lf 12684861595) (lf 1116988373153153070) (lf 12684861595) (lf 12684861595)) (node (lf 12101532530700077006856) (lf 990902975072010314) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1958119) (lf 1098999263142838320) (lf 1958119) (lf 1958119)) (lf 3391835)) (node (node (lf 1384489) (lf 963886874261880904) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 909801896485978120) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 909830486070214716) (lf 16577650871) (lf 16577650871)) (lf 1597492))) (node (node (node (lf 11611119755) (lf 963883575726948376) (lf 11611119755) (lf 11611119755)) (node (lf 64325255864341) (lf 765703202493775910) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241869853) (lf 846758101054357524) (lf 6241869853) (lf 6241869853)) (lf 8658067577)) (node (node (lf 83418980840616371656237060) (lf 954855485617012776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916332482716) (lf 909832140437930040) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852597349) (lf 909820590465564714) (lf 7852597349) (lf 7852597349)) (lf 3506487)) (node (node (lf 778263) (lf 138546787188788) (lf 778263) (lf 778263)) (node (lf 7315529803) (lf 1044950569250971730) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 9003056040948131495986) (lf 7852679251) (lf 7852679251)) (lf 3309929)) (node (node (lf 12416524425) (lf 9298167932724164952142) (lf 12416524425) (lf 12416524425)) (node (lf 8929188018558074372242) (lf 846751501300236296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114361) (lf 1098993765584617540) (lf 16712114361) (lf 16712114361)) (lf 119859854393416))))) (node (node (node (node (node (lf 90119) (lf 6420169578360718196752) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 9150593986731289870426) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 8560136001704948105224) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 134148204101700) (lf 8389615675) (lf 8389615675))) (node (node (lf 11544002698) (lf 756690502795198492) (lf 11544002698) (lf 11544002698)) (node (lf 1499191) (lf 860290894061338662) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 990873288056537108) (lf 6510321693) (lf 6510321693)) (lf 17249050849)) (node (node (lf 116558702747794) (lf 9298113868637915480104) (lf 116558702747794) (lf 116558702747794)) (node (lf 516151) (lf 105015709368376) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 846774590507466800) (lf 16443580645) (lf 16443580645)) (lf 3178813)) (node (node (lf 1564833) (lf 12214403126) (lf 1564833) (lf 1564833)) (node (lf 7315529797) (lf 120953527591004) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 7674692312553558081592) (lf 16443662547) (lf 16443662547)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 136349106503696) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350187) (lf 860290892048072712) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330785941) (lf 8117513223126915891208) (lf 121510330785941) (lf 121510330785941)) (node (lf 68726792364093) (lf 8117513262709334491216) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 1099000915765919782) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053717661) (lf 9003056024455457079316) (lf 139103053717661) (lf 139103053717661)) (lf 3440913)) (node (node (lf 10330428896601853558792) (lf 136350985551916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 56630151028807) (lf 114355585286212) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 909830483788398640) (lf 15503777959) (lf 15503777959)) (lf 3424585)) (node (node (lf 10805813393) (lf 14227767368) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967695) (lf 7674512142180183867400) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028083) (lf 9002902921859335503928) (lf 139104933028083) (lf 139104933028083)) (lf 3441021))) (node (node (node (lf 40133852209157) (lf 92362466721816) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941189365801) (lf 1099000913752653832) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 846758097833033748) (lf 16711950551) (lf 16711950551)) (lf 1153060609606779068)) (node (node (lf 1204243) (lf 774711498374479912) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 6375899184) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695248) (lf 7674674288259443916838) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490077)) (node (node (lf 14698373275) (lf 819750794525327406) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 1004417079401119814) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1044943972181000240) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 88859811120682653817520134) (lf 123159664394326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223433) (lf 765686706665242632) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 891816085010546748) (lf 8121147447) (lf 8121147447)) (lf 981891931620196380))) (node (node (node (lf 5033517067) (lf 12482723864) (lf 5033517067) (lf 5033517067)) (node (lf 133053122240658) (lf 936830092729516052) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029675210) (lf 7748461254658811691028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056439)) (node (node (lf 1220629) (lf 1134999473396023336) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 97862910771250) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 9002812842170206535722) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 12684861589) (lf 12482723892) (lf 12684861589) (lf 12684861589)) (node (lf 99740291233317385788735498) (lf 111057922941002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 9002839868166017318962) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 31339370061833) (lf 1135024762163740744) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020455122562727954) (lf 74774038839304) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872496543863466164280) (lf 1098981670956924988) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 589859)))) (node (node (node (node (lf 1138823) (lf 94567664025616) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 105012488036360) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 945830694041976840) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 936857581392625734) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 8264898035527627112476) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 91265841004582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 8560181044298291658772) (lf 68725718556701) (lf 68725718556701)) (lf 3187075)) (node (node (lf 5838675991) (lf 11543150636) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 1099000916973879352) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1098976173398310960) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 1826971) (lf 123157516910646) (lf 1826971) (lf 1826971)) (node (lf 1495254456089575498) (lf 127556167499880) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16846315731) (lf 9002857885863061717048) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 7896134284241535614992) (lf 11208302727) (lf 11208302727)) (node (lf 12684992683) (lf 891787499385962504) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206549) (lf 9003056017858387312648) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672121417788) (lf 9003056064037875679324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44533509529617) (lf 136349911810076) (lf 44533509529617) (lf 44533509529617)) (node (lf 66524279136281) (lf 93464864260138) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763703452) (lf 8560054953404329705510) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3375385)) (node (node (lf 3959660571) (lf 1116987273641525292) (lf 3959660571) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 122610311200836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 103361341259824) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391821)) (node (node (lf 319523) (lf 16643981384) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 9002677715489687502856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028053) (lf 909828287046959160) (lf 139104933028053) (lf 139104933028053)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 954855485616750616) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369121227842879528) (lf 860280997248581652) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16644751572) (lf 1044916484390125588) (lf 16644751572) (lf 16644751572)) (lf 1056887)) (node (node (lf 5570207763) (lf 774711499716657192) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 115455096930352) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 936839987327434790) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522847)) (node (node (lf 10478020867438799962132) (lf 116559910174766) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 44535120453641) (lf 1044943972181205062) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764498567338) (lf 111057922768944) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3424597)) (node (node (lf 127005875314855) (lf 136354072559706) (lf 127005875314855) (lf 127005875314855)) (node (lf 12396644407632502259728) (lf 8560054936911655288840) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 1044938474622844988) (lf 16712130791) (lf 16712130791)) (lf 11274616867))) (node (node (node (lf 1663115) (lf 14362001432) (lf 1663115) (lf 1663115)) (node (lf 31339638579221) (lf 990873288258060308) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 9002839851673342902292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023663)) (node (node (lf 29138736029701) (lf 113260972589096) (lf 29138736029701) (lf 29138736029701)) (node (lf 68723570745373) (lf 860290895269298232) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 846770192997908522) (lf 1892547) (lf 1892547)) (lf 3227955)) (node (node (lf 8117414157133615939732) (lf 13825065012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212802) (lf 1004418179583852624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248886993) (lf 1098976173398458418) (lf 17248886993) (lf 17248886993)) (lf 3514795)) (node (node (lf 89464347826477860678582280) (lf 8265096221399022469198) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211795902611) (lf 6936804508817045258248) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130805) (lf 1098987168514752580) (lf 16712130805) (lf 16712130805)) (lf 14228676692)))) (node (node (node (node (lf 1597579) (lf 100065222246416) (lf 1597579) (lf 1597579)) (node (lf 129204227498123) (lf 12818677855) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327135043605) (lf 1098953083654275080) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 9003056051943247773766) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 95667980976156) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 1004417077253636134) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 909808495837659156) (lf 139103322218715) (lf 139103322218715)) (lf 3285391)) (node (node (lf 12282159239) (lf 819749695013699628) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 936852082962071612) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 909828284765110320) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 12482838586) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100948774286038799349235726) (lf 134153237332076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 945857082321043512) (lf 2007157) (lf 2007157)) (lf 3408249))) (node (node (node (lf 11208417415) (lf 8043744265628499492880) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 945830694914506760) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134471) (lf 747678906567671828) (lf 14430134471) (lf 14430134471)) (lf 139105067245757)) (node (node (lf 82209907429036952849072136) (lf 7896134290838605381660) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279021593) (lf 945849386612178986) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 91264028901414) (lf 778331) (lf 778331)) (lf 3490073)) (node (node (lf 10537361555) (lf 8265123224305089069100) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 12818677828) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 114354578554928) (lf 16712016101) (lf 16712016101)) (lf 3440975)) (node (node (lf 1409192) (lf 119860592590926) (lf 1409192) (lf 1409192)) (node (lf 8781650092016033906830) (lf 6936723444023752441864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 9002947957855609290808) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 94562832187416) (lf 92918464454791) (lf 92918464454791)) (node (lf 32439284441139) (lf 860288693830090772) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 6936777493816350752788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 974959)) (node (node (lf 12013707411) (lf 8264916056523206393896) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 12818677808) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821457) (lf 8560226090190170095654) (lf 17248821457) (lf 17248821457)) (lf 3309863)) (node (node (lf 10478164998020038606868) (lf 136351119769646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729259970569) (lf 936859779543466058) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1098993765584617520) (lf 1957999) (lf 1957999)) (lf 3424599)) (node (node (lf 1035923583082487942) (lf 138555109113976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206673) (lf 846751500763267080) (lf 15101206673) (lf 15101206673)) (node (lf 16577880247) (lf 891816087560699964) (lf 16577880247) (lf 16577880247)) (lf 11543273516))) (node (node (node (lf 13624500363) (lf 16912449560) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 1098983322371915796) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555816989) (lf 7674692292762348781588) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 83418980840616371656237074) (lf 123156577386536) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 139100906021037) (lf 122607895085112) (lf 139100906021037) (lf 139100906021037)) (node (lf 1089999768121016514) (lf 9002857878166480322602) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3506485)) (node (node (lf 778273) (lf 15033172020) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1098992666073096272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753462165712) (lf 9002947954557074407474) (lf 140753462165712) (lf 140753462165712)) (lf 3309923)) (node (node (lf 101716168335497) (lf 9298122896727891165262) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 8117396129536604045320) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283625) (lf 1044949469739221060) (lf 141303956283625) (lf 141303956283625)) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 747672311309844488) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832804051) (lf 7674755336560062316552) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 8560235117180634153034) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 100066027552796) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1044926379995160614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 9002956945263654748180) (lf 139103053766813) (lf 139103053766813)) (lf 3293449)) (node (node (lf 13745439023113) (lf 116559775957036) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704851525) (lf 108858027065412) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 101162317971504) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967755) (lf 6789068426640514777096) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329169461) (lf 1098979471933341752) (lf 68727329169461) (lf 68727329169461)) (lf 3187075))) (node (node (node (lf 1122313) (lf 8265123208911926280208) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 74774039224328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430036119) (lf 6936741465019331723284) (lf 14430036119) (lf 14430036119)) (lf 139104664395965)) (node (node (lf 10805715081) (lf 9298140883638609985564) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 1098983323848310826) (lf 16644513974) (lf 16644513974)) (node (lf 1827035) (lf 91266713255974) (lf 1827035) (lf 1827035)) (lf 3375389)) (node (node (lf 12550627475) (lf 954858784151732270) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 134148203995204) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 7248314416) (lf 7315742795) (lf 7315742795)) (lf 3211601)) (node (node (lf 1867948) (lf 123159530176596) (lf 1867948) (lf 1867948)) (node (lf 5436465169) (lf 8117315064743311228936) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982748884) (lf 990893080339775544) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 113262784528408))) (node (node (node (lf 11275411590) (lf 426008) (lf 11275411590) (lf 11275411590)) (node (lf 133602945163411) (lf 122605479165972) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 828743699860488212) (lf 121510733373595) (lf 121510733373595)) (lf 2105591)) (node (node (lf 12013756563) (lf 95668786282536) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 134155384815664) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 9003056034351061729318) (lf 942183) (lf 942183)) (lf 3195179)) (node (node (lf 14832345243) (lf 8265069182209072152622) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 1004423676739420234) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 127550597431344) (lf 1958095) (lf 1958095)) (lf 3178845)) (node (node (lf 26940786663433) (lf 1008922871206674504) (lf 26940786663433) (lf 26940786663433)) (node (lf 63227757764691) (lf 936823494652854280) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 936852083834486844) (lf 2039929) (lf 2039929)) (lf 13087719478))) (node (node (node (lf 11611119761) (lf 1008919572671741976) (lf 11611119761) (lf 11611119761)) (node (lf 64325524299797) (lf 860285396503117862) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 9002857866071852417044) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 117108525670547) (lf 963862685005971496) (lf 117108525670547) (lf 117108525670547)) (node (lf 138551150198956) (lf 1004413779926663224) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047258181) (lf 936842188229836842) (lf 7047258181) (lf 7047258181)) (lf 3522871)) (node (node (lf 86441664369572614215221262) (lf 1008919572671742004) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738821) (lf 115455969452114) (lf 6241738821) (lf 6241738821)) (node (lf 7852679219) (lf 1098976173398786098) (lf 7852679219) (lf 7852679219)) (lf 3342697)) (node (node (lf 15637881001) (lf 8265123246295321624660) (lf 15637881001) (lf 15637881001)) (node (lf 8929206032956583854226) (lf 7305757404690416893960) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018089) (lf 1044956066809086020) (lf 17249018089) (lf 17249018089)) (lf 1008919579315667022))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 9298167939321234718810) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 846751503984590856) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 7674755370644922777670) (lf 8255135803) (lf 8255135803))) (node (node (lf 11544002704) (lf 92369446043676) (lf 11544002704) (lf 11544002704)) (node (lf 31339772796967) (lf 846767995786592294) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 1044916484390289428) (lf 68725987057693) (lf 68725987057693)) (lf 2105593)) (node (node (lf 14228357269) (lf 8265123222106065813544) (lf 14228357269) (lf 14228357269)) (node (lf 516143) (lf 122607895412792) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 990889780730806320) (lf 1908965) (lf 1908965)) (lf 3326269)) (node (node (lf 1269911) (lf 113261912113206) (lf 1269911) (lf 1269911)) (node (lf 7315628113) (lf 122610311331932) (lf 7315628113) (lf 7315628113)) (node (lf 16443662515) (lf 8117414170323392626744) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 105012487815176) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443482325) (lf 8560280116893024223240) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672658419804) (lf 9003002015344788996178) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26939175854089) (lf 117658213859356) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279136309) (lf 860288695306485802) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520916) (lf 1098959680724369428) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3457297)) (node (node (lf 10330428900450345598984) (lf 138550008840236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 43435608825863) (lf 122609505796164) (lf 43435608825863) (lf 43435608825863)) (node (lf 1908841) (lf 936852081955274800) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 15100813469) (lf 14362001480) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 7748299118475156291592) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320661) (lf 7674755362948341383224) (lf 136905641320661) (lf 136905641320661)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 11274616856) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189365777) (lf 860278798225293332) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711950549) (lf 81368424251412) (lf 16711950549) (lf 16711950549)) (lf 1139548161054572732)) (node (node (lf 1543675923) (lf 6715389554328785485864) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 14965833776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 8560118003799113007142) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 102266258800686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 945864779774967878) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 108858899480624) (lf 16846250187) (lf 16846250187)) (lf 3293523)) (node (node (lf 100617059377319) (lf 136353804124246) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416017) (lf 6789167505832317108232) (lf 5436416017) (lf 5436416017)) (node (lf 7986896951) (lf 909830483788464188) (lf 7986896951) (lf 7986896951)) (lf 1008913529384468508))) (node (node (node (lf 1171595) (lf 589848) (lf 1171595) (lf 1171595)) (node (lf 133053390676114) (lf 1004417076045676564) (lf 133053390676114) (lf 133053390676114)) (node (lf 8191345281055680184474) (lf 8117396136133673811988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056431)) (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723570860061) (lf 936846585403932722) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 6936804527508742930474) (lf 1876163) (lf 1876163)) (lf 3178801)) (node (node (lf 14832345237) (lf 102259413696564) (lf 14832345237) (lf 14832345237)) (node (lf 129207314800843) (lf 122609103372362) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 9002857882564526833714) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 57728186064937) (lf 1008926169741606984) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 1098953083654111240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259417144) (lf 936857579513495620) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 589891)))) (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (node (lf 96218878664843) (lf 12818571332) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045637) (lf 990866690986770440) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 8117513257211776352326) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 774704901304713244) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 891803992060379174) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 9002902902068126203924) (lf 8389369885) (lf 8389369885)) (lf 3219847)) (node (node (lf 5838921751) (lf 94562832252972) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 105015977476156) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 846777889042399280) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 1237135) (lf 136351656640566) (lf 1237135) (lf 1237135)) (node (lf 1495254456089575492) (lf 127550597431391) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16846315699) (lf 891813885987291192) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 8265069165716397735952) (lf 13355786375) (lf 13355786375)) (node (lf 1417387) (lf 909801897895477256) (lf 1417387) (lf 1417387)) (node (lf 1098999269653364884) (lf 1098953083654602760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852565098911132447113276) (lf 1099005860212736104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035389081661512728584) (lf 138548935098396) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339638497305) (lf 891806191083634730) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232471708) (lf 765703203366191142) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3408153)) (node (node (lf 6107144219) (lf 1135001672419442732) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 127550328700991) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1098981670956531760) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457357)) (node (node (lf 352291) (lf 16912449608) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 6272640657369000624136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641205973) (lf 8117504242315940200504) (lf 136905641205973) (lf 136905641205973)) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 963862685005709336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215841098488869093392) (lf 765693306889125908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644833494) (lf 81371108605972) (lf 16644833494) (lf 16644833494)) (lf 1056879)) (node (node (lf 5570453523) (lf 7600833269868454576168) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 122609640030256) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305041) (lf 945847186716393510) (lf 15101305041) (lf 15101305041)) (lf 3162407)) (node (node (lf 10478164982626875818004) (lf 117659421818926) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57729259986953) (lf 108858899685446) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501029) (lf 1044949469739221040) (lf 8389501029) (lf 8389501029)) (lf 3490133)) (node (node (lf 100617059360903) (lf 138553095848026) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101206735) (lf 765686710691774472) (lf 15101206735) (lf 15101206735)) (node (lf 16712130775) (lf 103361341325372) (lf 16712130775) (lf 16712130775)) (lf 11274838056))) (node (node (node (lf 13624270987) (lf 14630469656) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 1044916484390510612) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 846758098370002964) (lf 1810525) (lf 1810525)) (lf 2023647)) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900734477227950124) (lf 1004406083345154104) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990891) (lf 7453331375972059414570) (lf 1990891) (lf 1990891)) (lf 3326259)) (node (node (lf 270363) (lf 14227767348) (lf 270363) (lf 270363)) (node (lf 981897982089117834) (lf 990906273606893648) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181819112) (lf 9002902918560800620594) (lf 17181819112) (lf 17181819112)) (lf 3539297)) (node (node (lf 12416524455) (lf 8043744299713359953998) (lf 12416524455) (lf 12416524455)) (node (lf 133605361361107) (lf 828737102790721544) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130793) (lf 936859778536783940) (lf 16712130793) (lf 16712130793)) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 102264245534736) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 666607518017028104) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544200348022960848916) (lf 7674737322161552801800) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846250171) (lf 8117504252211544850506) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 10469408796) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 945847187588923430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 9002920916466635718676) (lf 123709890977949) (lf 123709890977949)) (lf 3293443)) (node (node (lf 14429642887) (lf 102266124582956) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 1044940129527726140) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 936849882931986480) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 1318945) (lf 113262180548666) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 134148204101727) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 990893079265837112) (lf 68727597867093) (lf 68727597867093)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 8265105194513416765456) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 990866691188293640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16577650899) (lf 7748380189865518874644) (lf 16577650899) (lf 16577650899)) (lf 139105067049149)) (node (node (lf 10035389090458612408328) (lf 8265069172313467502620) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 136901614297257) (lf 1044928579018416170) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 936839987327270950) (lf 778327) (lf 778327)) (lf 3522841)) (node (node (lf 10537361547) (lf 9298167914032467279916) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 7248535620) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241449) (lf 115454224400432) (lf 15638241449) (lf 15638241449)) (lf 3457359)) (node (node (lf 15302230184) (lf 123159127523406) (lf 15302230184) (lf 15302230184)) (node (lf 1712209) (lf 747672309497905160) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863572) (lf 8117513249515194957880) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 927848735286345744))) (node (node (node (lf 92368641532038) (lf 927836086473162776) (lf 92368641532038) (lf 92368641532038)) (node (lf 92487031319405306755432466) (lf 1004403881905946644) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439179) (lf 7748434233061047418900) (lf 121510733439179) (lf 121510733439179)) (lf 974943)) (node (node (lf 14161191059) (lf 9150359772062875484200) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 7248535600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206689) (lf 9002956955159259398182) (lf 15101206689) (lf 15101206689)) (lf 3326247)) (node (node (lf 10478164998020239958036) (lf 138550143057966) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57729796874249) (lf 1004417079669555274) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 1044956066809086000) (lf 7449731119) (lf 7449731119)) (lf 3490135)) (node (node (lf 1035927981128999046) (lf 963883575726948424) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123159329751184) (lf 74771354484744) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781975) (lf 8117477222917199183932) (lf 16577781975) (lf 16577781975)) (lf 13087637548))) (node (node (node (lf 10537279627) (lf 113254932742168) (lf 10537279627) (lf 10537279627)) (node (lf 33538930286613) (lf 1099000914557960212) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869909) (lf 8117414150532183326740) (lf 6241869909) (lf 6241869909)) (lf 9445859000902036996286)) (node (node (lf 83418980840614172431630340) (lf 136350717116456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100906021021) (lf 891813887665029176) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1044928579018194986) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 221207) (lf 16643981364) (lf 221207) (lf 221207)) (node (lf 5436432453) (lf 1099000918584492112) (lf 5436432453) (lf 5436432453)) (node (lf 17181769936) (lf 9002956961756329164850) (lf 17181769936) (lf 17181769936)) (lf 3178857)) (node (node (lf 128105521160359) (lf 8265123242996786741326) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 8560117987306438590472) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17249018101) (lf 990907372917112900) (lf 17249018101) (lf 17249018101)) (lf 16913031292)))) (node (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578930204810) (lf 765686709819359240) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416787) (lf 8117477194329896861704) (lf 16443416787) (lf 16443416787)) (node (lf 68727329366109) (lf 8560280153176907939914) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 102265050841116) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 105014501408806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218709) (lf 8560280123490093989908) (lf 139103322218709) (lf 139103322218709)) (lf 3326217)) (node (node (lf 31337759285257) (lf 117659287601196) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 122608834625604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1098979471933243440) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 2214797329) (lf 136351925076026) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300559) (lf 6936642379230459625480) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676557187077582389332) (lf 7674737348549831868472) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 756690501989793816) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260774) (lf 122604674187272) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 7453250299084138692628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975708)) (node (node (lf 14026940553) (lf 9150593952646429409308) (lf 14026940553) (lf 14026940553)) (node (lf 136351858475176) (lf 105015708942384) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 1098969576328527910) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 14698111123) (lf 1135002771930906670) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 134155384815684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 134148203774000) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 9003002001051137835064) (lf 2023543) (lf 2023543)) (lf 13087506460))) (node (node (node (lf 11275468937) (lf 123151745187864) (lf 11275468937) (lf 11275468937)) (node (lf 133603213598867) (lf 891794096455729172) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139035) (lf 7305739396888977145876) (lf 138003542139035) (lf 138003542139035)) (lf 2105583)) (node (node (lf 14161240211) (lf 11274715176) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504365) (lf 860288695843356722) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 990885382684278826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 10805813397) (lf 9150512897748741242926) (lf 10805813397) (lf 10805813397)) (node (lf 6107553867) (lf 1044946171204288575) (lf 6107553867) (lf 6107553867)) (node (lf 1958063) (lf 1099005860212703280) (lf 1958063) (lf 1958063)) (lf 3293533)) (node (node (lf 57727649128487) (lf 981902372551442504) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222141603906) (lf 945830694041813000) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 8560280145480326545468) (lf 66528306077753) (lf 66528306077753)) (lf 12482723875))) (node (node (node (lf 94568470151306) (lf 1135023662652096536) (lf 94568470151306) (lf 94568470151306)) (node (lf 11363464596172608782356) (lf 801731999512805414) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321749) (lf 891794094777991188) (lf 6510321749) (lf 6510321749)) (lf 8658034785)) (node (node (lf 10470203538) (lf 1008898681950765096) (lf 10470203538) (lf 10470203538)) (node (lf 138551150198940) (lf 936849883938816056) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 1044928579286925354) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 1319067) (lf 1008926169741606964) (lf 1319067) (lf 1319067)) (node (lf 7315480645) (lf 1098993770618060882) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 846777889579302968) (lf 7718199347) (lf 7718199347)) (lf 3178861)) (node (node (lf 15637749897) (lf 9298167936022699835476) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056095482002) (lf 7453331357280361742344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712016057) (lf 1098999263142838340) (lf 16712016057) (lf 16712016057)) (lf 1008926176385433690))))))
set_option maxRecDepth 524288 in
private def p24180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe38486ee80171d84005475f8ec21d7a3a3c7610e8d1cde3c487368e9b1e643a646f38f321bca3aac7990ea91c963cc87248eeb1e8c3d0475b8f461d6a3a5c7a30e951cb63d1872c8e031e8c38046f18f461bc2366c7ad0d991ae63d686b88eb31eb43ac47538f5a1d4a398c7ad0e611bfe3d686fe8def1eb437b46978f0e1a5a3b9c7870f1904ce3c881328e531e4439446e98f221ba239ec79f0e791b2e3ce86ca8e7f1e7439f46598f5e19623b8c7b10cb11b363d5865889bf1dcc26f46cb8ee2137a364c77509bd05f6365817c8d771b340be46b98d9205f2099c6b902651a5e35d813280171a5c00546938d26002a348c69100151afe0ce84b309961d943d186bf025a05443d086050c561d8c3d686ff04ea0b1e18182c688a712d42294431896e10c2219c4b708650e5625c8394873312e41cc43e5862a0f92784c4b30991131625984c4898f12cc2634ee586123b9276ec1f11db93b663338ed89d8315047604ea586323a92753c3191d4d3ab62c88eac9d2f0c6474b4e9386063a4a6a8c3191aa13a1e1888e869ccb0c347324e4b893a392a11fc30d047d0ed626083b488cb12f4232437586320dd21b7c31906dd0db618c836c875f13041d743ad89820eb21d9c4c107650a661858298853b0c2c14e429f86160a7a1fbc31b07ed0b6e18482da85ab0c2416a42d386120b4a1ffc31b07fd0fe618d83f886830c5c1a0443f897e10fa14bc30b052d0a6e185829a86870c5c1a1433f862e0cfa19dc31706750cf618b833c86e30c641b8437386320dca1fec31b07f911b625e846c88d312f42344467897a119a235c4bd08d5136625d84d89e0f14240dd4e75861639d2782c0c300620752781c1231e031d9c358c7990d613bfe06b81049dfb007c18f4efb81f23be675b831e9def13ac2da46d98f321b623abc76d0ead1be63cc86f89deb00c40ca4ef38abe15ba778c1d309c206ea669c5a1063e1c543c74c35986a334a667c429020d1aa6354878e8133027404c8018863f0c3c18f42118282084261bc867130a0aa447543fb86360fea61acc35186e10546674c35881a102461a4eef861a02547324eed881a37da775c415081a37e2774c14301220652773c19d0ede0544363c70b0d8d3b9630782d4899b12cc2664ee38a3614ea770c55b0ab213d276fc7670f2f1e643cb42ab8556211c15688e685570ad415588629c4f328c6ff840b1c4d0fee2c883fa9db73b6c4394cd78d061902669cc3b19ae102c6694d559a7e31442058d5487f703841fd42d786120b5a76ec02d00ad1b8e38486e29db723dc154898e889712fc25d844a9db3197c3224ed7805a075a291c5230a3e19da747c6831d1d3b5618d83fa9da71dec34ec7610d393b4618b8519067d3b3e28d81d285b30c2416c4ecd8cf616643154243861a090a765c50903793b2627e852e8acf08fc2b1c5670ac613d2763c35509fa0c7a762ce451d8a258c15689769d8b391442e4bc197822f940ef8c2a996b32d40f18d3a9d870c242c1858705a93b060d7806504153afe11981bc8e2b1d8438a4ebd8a1216d2354c7610d513aee31e8eb9884e16da75bc7170d571c243554c29984a30a42048c0e9d6b13a4275861a9c9314947244eb381e205421d8c4bb07a2025c1d8464980fa01ec324803100313ac630486810ced3abe03282088dd71e743754ead81c20ffa145c30505153aae34d870e84bb0064726825d05353aa628381b9845e06e2753c06d06dd3a9609d813706dd3a8e25f8e4f003204d40ca46e58f5a1b92750c4b30996053c74fc7651d3b1e8c35f46098c16182427a4d5180da0dc2611cd5106fe352260ec54706da184427a4c0b9816308c1bf8c1c9d37183424e86449d3304bc22a4e9780da0dca74ac2f90c8d1dae3b6876a9d27181c09882c69d230c2430b8e8f8ab219da746c59101c20992745c58109ea17342dc4e8984ea105406580f89d0f144c01383308d371e7c34d4e858abe15ca741c16b01093a06341863e9cff1d4c3d686ac9cfb1a343864e7b8c3e104c2d14e79817e020a3c0c7910f0139de31085a29ceb176c08c829a9ce7163c30c82668beb103406680f88bd717ac2fa86769ce304342e18e6f824e39b62f38e6b8d6a1db43cd4e698856041a733c55d0ae539962af8242836f141c0db4e638bde17f433b4e61863239822bbce5901fd15c62b8865f0aed39862a5807506e1396606980d103291b3e72c86ce84830c341204e31898215a41da464982b2057c03d819501a238c2323c6470cb61922718c081003205640af8e309cbf34e41c08d329cbb13041d846d78a0e142470146998d321b5a393c6d50e3f1d8438f47198f3a1c9a346c68d0e31396e38c8e598f3a1dda397c7890e5d1b6e3ce86da8e8b0e0469c46958d2a1d123bcc50d065d1a3e34787788e371a3c38d46d18f3e1b4272bc5071c0108f6186823c8ddb1e7436746df8dda1e4436f4e5581ae10840824e53816e39463b486a78f121a9a727c113022e0062726c11502220062725c60d027611a2724c03903ad391e06a82648b7b015400c45b78b7a13942db4e459c8a0acc15388629c8b263c15288729c870b7c4cc4e418b0e099271fc01109da076271ec40f080636e271dc28f057938e6275825b03b10846331865b04220b6271bc6630cb604e416b4e35878a0f1c1dc882e9c6700c4718c0350329) (q (ReplayFast.packedGroup 6 0x1aa42d0422d954608b45238a8b150a29f415d81fd03fe2a0c54f8a1a954719d4331856e953f047c42e4a8b951619ac184866304663afc17d850902d618fa545c30904660bf253ec309061609f41388aa314fa29e62c38262845b2a7c5458aa306160c247d48a7d0cd6198c7fe822d061225a611982fa845b2a2c18583091f5229f43358663061a08b40de84e304362a7c53c896902d218fc17e422d953e0c2c1848fa914fa2a2c1168a79057606cc75f8969954619ac1848663150a19041398621058a25a2116caa30cd6198c1168a9f1ffb19045428273153318844bc4a8b953e2a2c1c48a99085a059c0834ffb8026040a7fcc2c503613fde2ff82bc9feb14142dc4ff382ce041210cc06b04310a361a7850d004a0a327f8c435153714641a0467181ae040a15dcf071fe20c2c55182bb148e258c7f7827514f90aee551830906163ea454d8a7d037609bc2838a830ce20aea7f8c30b05723fc454188df0552217254dcaa3061606ec2838a9b0ce225dc15d85df150519c6331830b0ce20ae43004ff19fde29f41858f07154609bc15c8a829fdf0c2418582631fdb13940dd47ad87a61eb24bdc3030c0a1b324b3c96b05c6265244cc89912f60b9c4b34feb89d60cfc1fac3f5087d3fa634385390add162e2c7858a9fcf26344c283cb10293f96302862c9fc7133c1eb420f803202641074fe18d1606a41ea84d89ec7023c7b14fdf8cba19b42b74fdd8b8604342194fab834602347d584cc9fb7051430c84689f4f19f47d34fd98122024c00c4fd7825a18141634e1788e20d7c1dd8e169fa7068c1e584cc886304342e184308e031c0432c4d459a8a0d2469d476f81b6006237ec4cd1fa61bf43b74fd580d6021274fc19d025e11d474f8f089f970ab47e54fd3855a095e08585c504ad3f4608c843e9cf7180c73d4fcf8342049a7e6c5c30bc53f2e0858fc481b7037c06d81949f930fa422748bd8906121423888bc9177120c242847f11753f1e006805c9f8b19fc7a4c1a11e913f0e00680849f8314dc2b84fbf861204e40ca4fbd892e13627ddc13905b13dce32d85729c7301247b942959c720a527dcc06b043920a61dd83c9078a20a27dbc5870b711bee37d828a9f6b02740e782429f673cfc05a4fb1809226b27d0c5691f413ebe02481269f5b3ca40ab47038e06054245fc483091e22fa739c2671ce616442344fab872e1cde39b87689d2709547494fa981aa09827d3cf091ca618aa4afc08d0116257a73dc67d1cf53e9604c82429f470c6c18c84669f4302841214f9f801e03fa7a6c59d01e2328a39acf4d0e693e7632d865f1f3711ac0c48e5c9f331ea40a947038d8a1c0a7cbc1291e8f3d1c05746bf890e1afa107c20f04813e560e38243031e0a72757c0a11d5d3e4e01e81bf0a4e080a7c8c66b0c893d460d38f509f1f39640814f8d8c2e084c16c4f6186123d827c5c7af00313e267298f089f0f06240614f8581aa040a611cc231a693e0e27184ef0b713e06271821c9eff02340594f7d83fe15c2790c6851e413dee3418e849ef31d4c3b184cc9eef141c29d4f75899e191209bc135026e00627b9c10b024d0a5614a82649ee31d6c3994f01899a3c040944f6f8cba19943224f6d8856040a7b5c0d70842040a74dc6831d353da60f98ee29ecf07cc7834f6586be3d8e2ab83969ec3184c16b858b8b1619da7afc02f00b13d7630b82d89eb7183424a86449e5f0b9c7974f598d4e1da42634f578ec6131a7aac4871ea719f41984f518d1613627a7c1c7053a063c7324f4d8eaa10ca7a5c1a300923d262668f01024d3d1e35886a49e8b054c7a1ce9d0eca131a7a0c049016e3cfe72884cc9e7b0c741af8dee88ab181c1af84549e77393414e4f39811e0e6279bc61908d93cd603c80189e6711b423583e9095d3cc619185c9021e10ca797c12d090e067474f4f2d9d3a054a12fc61304bd3cae04980c284bf04f412f82da9e531b0435881228f531b1c3d44f27805a0752792c67d0906154473dce7b06613c8e28d81d49e43069c25184d89e3f04ec2354f1d8a4a0d0278dc14505f53c660a2861908d53c5e04a82409d3f3a7c0a94f15812a3b1a789c5050a753c4603680849e1f18342354f0d87720d7c1918e069e170c8c1ac4ee98f5e016a76dc7310d413b1e2af82409d5f15a412042378aae08da750c5190a753a6611981b49d1f1a543894e898c06114a73dc62d1ca71dd43b24cd38e2a1b2260ec50703751ec60d183c91ca60cc23d7c029005606523d6c55d0765015e00680568f57140c66947618c061d823d1c55d0ae91e862048c468f3f157c11f479d81c21644133425d861609722b3c30d0acd1e660ce8ea0899319fc264479189fe39ea3c6c4bd1dd11e2600e8ec68f0f182c747477985563b6a3b6c5411d5d1d8625a8e988e9f0c443bc470b86323072265c01f1d11082e0d7820a841306bc104436586260d92198c4b309950cae188832a851b0c441984257860a0a320e2c1ad0389070e0d681c2838306b40e04237860e08da11cc307047106c60d8825687c70c541f1432d86220cb2197c311065d0cce188833287bf0c541ef43e7862a0f9a1f0c31507c1115625a8454872f12e41cb46bb8e161aea37ec70b0df91ade38586b682fb1db40be47398eda1d3a362c76d0d891c263b687388d6b1db435a47078e121c1a34fc7090d3d) (ReplayFast.packedGroup 6 0x3eb286cc16b010d435e486859d12392f060f48bc0a1ab413426650d3924a434648682b310a5224e0778892a19f17ec866c42708a1432e2fd84508bcf17142f350c9828a11b2863c02f1da1431676f84cc99bb33740ee8c2ca1871664486501792720ba44ab4d019a0209e480b50c1921a42fe48b82e3124d42f604a81a5018542ee0358082a173003402c50b781b209920a0c2d91f760504042439d873a354283bc10d1e9141d6017833e99fb01c410e4cf199e208ac1128cfc99e337741138cf0a0ab103482a4f0183423c027b9c6671ee53d060cf8f4084bb13cc12e506389fe418a73bc27d1ced132633d84c8962f13e458b4e7b88e639ea7d5c3c31f550a5601a82949c73067c71c4f4d891a3d3235fc2e30d7d11d623a90769ecb13f483a4455811e3d92098c13108a942c60fc90b0a12704548494dd78bb6375a1fac5d307e93f5e1738fd69f7b069c7de4f55833a3d523c4c30f0f111eb604b87ac9c9712f472550b585fa42ce180813905b505a622b8372820b05a408250b18a0a17e477150af8a2a145c33b50a589364292145c5c5051542b62838202a15701ac854c0670481429e1988737073142961f4909ea147004c0608163010142860ff81b6a13f04ec234509d809a0aa47e7509b8cda199c2c98ee0a13300dc19e4feb801e044c7f550978a3a0cfa84ac0330329424e0e5829ca12326dc1e089aa872b02341e18394a11f06940498194993f103c20a8c9ea11b07ec02f508b8a1e070a844c1ff1839421e2c582669fa3130404b81949baf107c7e84dc79b8e0e241bf8dd69b8f372c1c08dc6a10b4214843896f01d221aa843c0f101d62172842c841112e03bc4525083836a07f42b850818ac213d283fc4d902fe060c23586671cb941f6039845d06e5087e035821ea0f7197c333863ea0ef04bc83b5079833a054283bc19d02a53de633f8fcc886319fc0d08f79086141d61a38efca0e7161c2da50538976130482950098a12402274fc67f1d3d41c6387868f0a5941be01680bf03e2016a520c5091481404600d9010a0db0354082506b84f6405a834c00f04c9419e2fd90368edb06bc11282350ed941960b48106a01706bc27c900a941311c450450638c3e167a830c235049d417e0098104a0bb10a4827505b8a1e008c0f181c2a0b300b402e505781aa099a2f0c5e10f2e1dc282ac57b0d5217d2829c0bf07ad414633986610add413e25d84bf0891413676f85e6a0970ad4738504984663b2a823c16b0c810ffe27783fea08b161c1335043884e190281cc64f066140de25d84bf089d1aa635485a2a06b12f42608ea69d270be432247018c0e1c047494fef846a070a7a5c0d501fd3ab618d8eac9e3b17742274b95805e0cf25c8c67d0c612e3630c814505b12dfe24185e31dbe3c2259dc0391e39132625984810b2e132458dcedf0bc52c5e0f4852c9613009c0e14ad98c1a11922ebc5d709e92b562a583729583114453c8abd8d0e19da55cc4a7027612ba554c4a7095e2a1609d846c94f311442e7844894e31774228432f8a1a0d3c012832e8dd3176c7e846d3801a0dc2127c1c3049e1ba43694a598026021252ac3c51e9529460098082949b14142c285f90b71002600481b0948317ec2dc4a3b89c613bc2d94a2594f22a1411681ad06120c2c1869037207228ec13082631fde004c2bc84ef09ca08845128b3b14ea2dfc55e830f1d7e102c29f8b1b15b208d45268b0903f607f45208ab917212936186827712712896184830b04c6139475f9037207228ec185830904c61394277830d04c2004c1108a25149a19ac331864114a229c45544a5184f608b44bc862114a208d45604a5184f60c3449c4a4d845a19ac331830d149a3afc3208a5914a209e458b4a259fde40dc33a8663144a29540fe856e944b0c24185826104c61394277830d002608842bc8fef147640e453c822d0cd6198c5128aab1d7e19045878ad515852c5e3108235127d289675f8a2495ab08d413e8621127d289620a830f045a06b433586630c8229c45768aa903f607f429f8a25162e2ae63c4850f19a529c613e8a98947740e45ca9037166a29c420a8a3b160a09ec116830906160c3413184ef206a2ae48218ad494770c3c11683090616098c7f784ef03b607ec0fe903514762e3456a8ab900461e2428782350e1a1bb40e15043846a24e253cca790a0613fc59a4a7986120c2c59d850114f22e52820c00d010540fe0098080a07b17fc15f503b86a63aaa81cc309061629e273bc40d0af639da59dc253167540de184830b1f51093611a824ca06b0c24186900ea06702fc7af503180a23b4c296502f8a1a14b2813c5851da908b6116830b061a409c551502d930a0ab44d6502b884e2a0a814c0a501013aae00e831f1d560142813c1f31d9d40962fc8a82a04710742355021855a244a80fc0bf00b140760868fcd203739ac091501988ae0fda80bc5df12ed405627785b4a027003c0815011804a047c0294b3b86120c2c59d8a7915c5403e0358220a01b152c03a8220a01714fc365500983de06ea71ac4e906e120ae4148e3513b20ef441550078a4a00e40ec500580b2400e006808086571434195500188ae3a5a7ffc02f06813ff62678448951716142d94a8586120c2c070859104d12a0e267845094fb0f4c0614a47904a091c4aa4a1b86120c3410c42bb81ee))) (q (ReplayFast.packedGroup 6 0x19b433d82ab056a14ac122804d12a6252c7e281a10aa2120c0bc8109214e3e2471542ab9e0a19ec15f8f1b05550afe15f8f050cf6237447688f5011e06842a88483214e37041a38d9a857f3c1433d82bf1e37237447688f5011e06842418f09214e1d8c190873108aa23cc1918b7f11e13c16475824512913c062278b7f911e1142193c12116fe0f54193485790ae21525bfcb7f064f0c9c49285350ae12dfe193855d0abe15ac0da88530cbe19b44928b7f05420adc48c8923076e19f40d084cd0ec61cc43b387550aaa246c485890d1226023c7988399123e3c04221891c96ff142430043598cfa3d22193c12106b214dc193892987aa15c242bc3b910ad170649483c5077224c2193c3590a6e15c486890c30abe04841db891906b2076c052855d09ee155433d88531236242c3e987d504a2248c782808f0dce06842668483050a429c3768b7f0ec61d9419383250ca617043728775038a1b2c313853f04713c1633d88531236242c4918f05122524a649583bb12513c160d08483011e3f2c2e290a7069e43521acc3591c0b141c2b8435982420f541ac445392360ee448c43598aba19ec46588531246246c15a81a121d6246473f852b077e247c2668fcb1f8a43543b38763122605dc32987250f2e1d641ac91090642247437483d907d224842398452985f19ec24181a11f4e194c5bf488f87d21ba235bcf271e09092e24181a1111d04861258537228e04846178e050cce197c41386b7104938166178f1b0242451c4128551088e204c40c881d0b3a0c747024c2f985e04841258537228e209c86b8570985f092c09088011e3614dc40c85510a12204c15985991b86381471781fb06aa30ba702c5091c0943f633d85972239435e333865f22793c6e4068121a28e157c090824710b23c6c49c4f4389120c741c74f1b8abe15744a583bd011a067c333865f0aaa3d0c4ab8949009202bc3508731072e0d741af8951092a450c2358f1b0c893d0e2af855d12960ef4046819f1e8625542238949129a0124077859d09120c74057841b0e961a8a7a1c19f056616644a480491cfe3d0c4a78441129904861258537228e214c486819f0cce197c87e8925123201242238121124e1ade2d590ef0ae1048648e831d01de435c244841b0ea2111435b891f021a048287ec55d1236067c1598919228243f44938f97123a45262d88b1a9f2f012415983bd011a067c0778f96a1fb0124159859921fa3d0e0778489063a049420d874b0d5d1b5e07781a1056644d42cd8f430ec61cc436b83989e03068433e84cd0ece1d3407784810b3a3c041a4841aa28f092c29b91458aba44e28a1c49d1e3d450648c891f227f012473f513d8a1243ba80dd01b0bc51ea607487a8a27715741eb513987ae15c23d4c551091e05543d48630a26f19fc17485510b32120c31846d786920d3c36b51358cfe133287dcedb015d004e009800f01453d667ac80ae9e073c0c263479981d20acc33f879921bd092e2af824b21f62034122880ea1f7202c125d0fb0496092448550fb9196091c46e507982320a7a7c4c321198d3d0e1df90fa972303a41758f55090e1d9c3b286b11d3a04840bb907892233d0c0ab489388da1074257488f9f122e4239dc73b1126223a39dc0e901d62442380c3050e011aee39d812f0d753b9e7738330a26718a432985e2a2631c7c58447358e6a0e6273fc10d225239fc093512f9d3a05521adc31d06b544a608691288f3305dc3cc512d8566237a895c67f0df944a619185c308651bf60d086fca24f1254235512582f20e62891c0e902a944860128ed3205d447e7808f49021604344b1898b01de110c4c4511d891218c288dc0dd032939ae7358126a23318943108dbe97972ee411a8bca9f933f24228511786fe369a88ac5130665444e0a2813d07f944460938e6b0bc5443e3bb86ed1611443608c829ca217003c02c51098b2e17a2883c5c5021600fa709cc2b1c020d24709510585ee1912881ccff179e0d5467c510183461334728ce51015d2c262898b08a1ff0d246cf50fd888224726eec759026105be6f084cf1bb905560aa816f02ad43ee33f8f0082e30fa47ed41298bd21e6c35a8125825205c4092415182ee054235fc67d0d7d436e19f809d047939b660d80390ad2425a663c451089e107421f4c2d82d60c024adc84711ce0a9446f495992b22fdc0ef8bb292b307a40ee8cc680ff01a403f494580da020a49dc02b087d216e4ac895b10b624ec87b8944983700e40ea4c158b8a39b471c46cf8a1e416c367852c9637199c32f90da8d23166458d84cc826716647e640ed983630b41a38c14807f166433d808d0972067c2f1879b0f261ad4384817d12f61b340918127072e0324031860301d203b401f81330d2143e601b843d068143d6263908521e943de0d085c5021619fc26687670d621be43cb828b024609d42f14c9f990e327c65250f58ece1d943588e9d024605dc0858151113943ce33d85990bc543c633f90e383421332743d0e3124901fe0ad807e8e3f1b5438f8e86a1df133c31f50ed80d2056c0424f0b83560652391c3231e1610cc3a98722a07702ac81d50eb9196013448c50e98cfe4352873c0e91121439615a88caa1c70a9c48950e1833a435286fcf030999437619184329bd70d3c1aa8dea9da73b4c02850db893e18fa7d6c0e90332) (q (ReplayFast.packedGroup 6 0x11d4451425185ba22a48918972840f094415f81210dae091429b857107aa15742af84e30cce197c3368327137a105c320863f05ba11bc228860112ea419415082b701de26340858207093a22ac0cc8f292245081e4db836d0952272c17b835f043626741038c3e864f048436b82450a6e15c41ea83b70cce197c33681a1082e190431f82dd08de114430082a1056e05ac87a42bf82421b5c12285370ae20f541db855f0cce197c19385b10c8218fc16e846f093212944a98951112a068415f84c6864f048436b82450a6e15c41ea8327082f16ac22843278abe048412285370ae225341ea895308fe06841db865f0cda1144300893905420adc0778e7b12850afe3b28e9d08e9094609086d7048a14dc2b883d5076e076c052855f1216157427b86670cbe246448d825112461b9c0d082bf123a16c431f846f09323c0c26342bf83421f543e986670aaa11fc18e84c70ece1d8c3a6873108aa3ce47b18921064a0d741b091430d96224407584170af6106a122c1210f52157415f888f048a23b42af8f050dae0c9c1df81a1048a199c32f894b11de16c431f846f0932131c70288f292970efc0d0824508fe0c7426387630eca1cc474e872d08aa3d8c479835d2286221c075838f04560552447c6d7024215742718919111e3f841ea9149092a0db4229891b123a3cf4490488f92321574491891b077e0afc4a585350dae199c32f85050c7e11bc49290e50aba223c24c8e9e92970afc36b855d0cce197c2b883b7129616c431f846f0932248c0d084c712363c0e70289209d3f2494491891b1242068489a8e058e6e11524a5c6d70ae20edc333865f0cda11442d5863f0c0211bc150888f9246247487581a1098e1d9c358812501de243215fc121057e1ea61ea8e04857f157c36b87a90cce197c193888f0a0a14d4320863f057e0b742288499094a254474f8894911f157c36b87a91e0a0c9c0d0855d0cce197c2aa866d0ae20edc44785ab0c7e180423782a1098e23744a587670ec6013435887311f9e04940bc810d072e253c1ae835f088625448a19084911f157c36b87a90ae20edc19381a10cce197c15f91350eca3a7422885b10c8218fc16e8499094a254423a88948f53157c48546d7849604842ae855f0cbe19b47a185370ae20edc1ea8f711376274c4d7808f03421b5c4bc87a9138211fc07785090c020a8415b8f03021626423d4c65f0aaa19b42d787a88daf04842af824b1e8614dc2b883d50aba0edc7b889d3034226ec04789af0aaa275489a87670ec61d54398912908aa3ce44e489cf064225e415990f70dae264444789c09ee3157c4ab47a98c020adc22189910f5227227a1c92712ae091447c4f3182623c967b8845499c7081c12a835f19c53c6e2368187087d222e077888a9e1b042c84e4e7b82163c0a2e4c08f021f043c2e4424b8a0e092a715c94b1292253c786895084970484494824a8eaf25ac4b689710eae258a43bc3231ba11ea608585c88eaf043404783b90b911ce67e087348e131dd4399462987760f1443b432792a6091447a424b84963812176c3bb078a268a155c3bb214d092e193855d0abe0edc12588710cfa0aac42c886710d221742a8848305d213142aa87630eca1cc43ba8f390c520c8c435844310d90aae12583b7064e19f44398483098a1d943ba913710b9092e155856b076e0c9c2ae855f0cbe155433682ed0496254c4d589b712ea154404782e90e72192c3ab8489063a03bc2ce87090c5d1ce64ba865f0aaa19b439c8757937a16bc2218601138a0adc08685c913191ce6244831d01de1674314870988361ce43d3462989121674318424b8aba155433e81a10496154424183310ec61d94398872d0c5225b44b58f39064625c42218f4312dd18a633e81a109060cc43b287750ec61cc43b387550aa2199c32f85550cda0ba47928e7b0c623f9432985950b3a180415082b70c521c2479c89871362042c221843313651c26715911e8c53268c4d48995134a3d8c0a2835d204611b2125c1a10cfa157c4a484cd0ece1d5449c85510cfa15742af865f0cda0ba4125894b0b2a1674300894d056e110c4a18f31129d0bb617689d105da25d417683271e3626ac2a8855d136e19ec1db866705d216643d488ab08a218a43d287a70eaa1c248948455138a42944e546298b320acc33d8b910c521e6c3018757139644a485289c49e370bb42af895285db0edc193855d0cce155433e81a10aa2120c19887630eca1cc43ba8f1b05da26b44dc808f1ec61154853835d139a0c8c4e3897705d218c47f2859d133e3f144df42ed864e3c6c1db867d0342120c19887650eea1cb43b187310ece1d542ae8667226e3e242a8896d22523d8c22a897106ba25cc80b82ed1e86225c852896ea02f43f47f2896f12ca3f161f490c89f1344dc4b54f1b864e157c4aa83b70cfa068424183310eca1dd42af8e57a26e24e25c8c59922650aae193855f05561cd6423824510b10aae1db83270aba157c33382ab1e0a1cd41228953034219f42a8804d0c3a405c49c824b1cf60abc5c8859d12a20d6444a894d021a42944a747358e6a23d2715c34f0692395a39ac1a10cfa155446e88ed11be023c2a8848305d2429c12583230b3a23c422188ee8b930c8c2e487349b83107423642ab8ad60edc193855d0abe0aac15fc8f7048a2552155cf050aaa) (ReplayFast.packedGroup 6 0x44027f2c66d138e0a6c8998ee09efb0acc4b54ce38cce197c67141f58f5201f40fa4f1b9fca113212fc6670cda3c6a0fac1f504be0f547be4239811e08e2176c347205d07d612f82ed00aa157484b85590ab607d40d987a883eb113c33681f51ee10bb676282ed10e21ea412f82ed0aba015484b909d0366113c2288e3f21de044c3dd906485db1ea412f82ed228d17a633d89d285db157401e85e905da1f747e587f28bd302fc2b885370aba01e402a90970bd1451e12f87a900aa157484b8079017e15c429b87f50bd3113c72785e8a2830384374513f85c2267a127c027049d446e33a867301b2446a749c6670cbe128c7494a0983f6282289ed0cd0c8928260f8829c917f282445f4a0b9156267417389d2917f22fc5054a09917e282289ac5b90c7d44ce00b8266875f025c1d74093812600ea894c50d162d449601a90d692a30acc4a8511d833a068442050fd8cea19cc2bb50c38a3a0cea81dc093022a00ea811c00d0396393401d4fd984e235926b1cd8d18b609d46b14edf90ba210417588749c5700e484b49c7a12609724a5c7db0fea0acc3dd47578fd20ee43f547038fb61fd42cc87f684bf1ea4381856b1b06271c29b855d0ab2354403c807d0aaa19b40fe81f31d7e08bc14e8ec51e9a38fc7f081a9199e030c0c4825f1296113424987569b032fb46c58d7f1b02363401284ff20751d5e81190fd1c5639ec3ab80e905c2316a73dd0c310cd38fe2f4844e9b07060476f45e98cda10fc2f4831b1dc1271e3d487030ad615742ad833b21c2030c0d4855d0ab2354429b856b0ab607f47b88ec505da3d323b7cd831b160dfc6bf470380f201f42b883d5018202ec381844f0ab2156c2ae81b30ede3dc41018e3f1c9e271a3b7c2bd03de04643b7470388a2113c2b883b70ab2156c2ae86750ce6155433683170642425c87c84350072003c0ca820303663afc88f822f01fe04ac15082bd09ea43bc12990731cf610bc2378fd910e222ac4ba89d3133a066407487029fb342740d084c70ec61d943988e9d1fb24474074814ea13b4274439512390e20664455511f857a07bc14f511d912a3ce44514fd992da3ce449c49c7889e19b42f481b31dc1097e0c4866704be0b6c4e38fd8a0cb419477051098b6241ea832c2f520c943f64cb83b913293d366d991171b251dbe33a86730cda00ec21f831b0edd271e2798264931f26f44e989751e9a22aa087c9ad138e26e4087898ea1af19d433386730cbe435a868c54306e138b66ff8e2d068e3842759d0d11d6543d62c38ebca1df199c32f8cd7084e19124a5c66d129543ae33a867321cb01a40338194a1c300cc19f44338eaa1cc42e18323224a10ca326c0690c99435e29181d8a1a3145428f8202a193056404250c3877221a284ec85d10ea25444204f8782fe3e1a840c5431aa1419613085a92136107483d425f802e097c770504d857a080a176c2ed136e0ee44d541f5857a07d437481190e6a0a7a811c8a3077222824a5c43f0636252a810d0210b3625b41dc896aa04326c41dc89a4a0370bb43f9494b8aba19d4339866d1dc2393c7f5894aa02f109c20e909a9fcb12847f04fcf89463f827e2c49f1fc10e36396838c9f27200412388589e1303a40cc867b0b323c2237ec3f10df9086e2cc867f043533ae1df90f691c703ac47145e98bd210fa673cce7045608946754ce799ce089c6c543ef89360fba36bc2ad0dad3e2689a85c320993dc633690931cea046484b8f438e6a10fa39bc3bf0646133439b8f389e7b023c1df810e8cb3068c1e184cc8c0f12e409886070cb13cb648d835f12413ca60c084d89e13042c2e2901a8eb71d6c0984f0587761152781c29b053204540ea4cfd85aa33f416b44878cfa03a42434edf831e030a73dc6670cda096c73d829e8daf068489a8edf0cfe1b5a4a8c67b12a13ace0ec820292a306744a84e9f825a0b847594e7b830e0b6a671c5a90c7d121e24381508a8b15147dc4c3f8cce197c320495185d625420a8c1991e121d9c3b286b11d3a05440914951890e166410dc21b1e1119663ad865892973f640ca47039fae0b9c0968702922336d42678dbe9153319c2678c628acb1594840488f833e44fa3e9c1190fa61ba23eac2eb11210fbe1f7909e8fa7164414f47a9824206f239cd02112491cd618d859109e91bf613085928daf1bf47e58f930bcd19360ae80848bd30fac22845e58bd219342f246299046091c4a944758cbe199c877441782760ff217bc67d05ed041606a842902090c9e051819485ef120c26242bf8b36166448242518906091633f85990489092e33f90e0848b131410dc7670eca1e5c3ba85e3040f194c76641218aba157c333865f040e092c09091490b62190431f82dd08de126425288710c522164434884110de11540ce83268243048412282070abe086c1ea87388437092c12282070aba157c27284e30cce197c336873510e214dc2b883b704a221a420b86410c7e0b742288601056e217443182bf093a0bdc1b6886f043621941318ce2857f21ac23f8841210a067448842518abe081c42c424b840e092c43a424590a6081e090855d0cce197c36b82450a6e15c41db83d5057e081c2d886410c7e0b742378499094a09444db89cb115611540cc8327825e3cb4399425188de068426384a5093211bc16e87630eca1cc474e825108aa)))) (q (q (ReplayFast.packedGroup 6 0x106433385590aba3544303807b0d66403c0d985e70d86166438084cf0de20acc14146f18cda0394077816d030e28247f2911f0f3a43d42178c0900922692141c5990cf60a0c37986f10f4a1e546e38b908e03179c0cf896705c6261c024899b132e022c0578edb08a91b0e2ae866d0fb625b449c896b12e63934024835f14123f940f78bca8bcf067c4dd89af0bce023402490fa88671ea411987a9024e07d40b78e93083201ec3fa8e4d13aa25dc33385590aba3544303866d0d6610cc50489ad13722734024835f17fd07d63d4823303ea15743d4812702de3a4c33385591aa2181c0558571076e1acc413881b1132205c410873308f21d6a359c667045e3eea303c4971e3d179e4dd8957077a262220cc1270ab215743d48d51015607d433385550ae20edc20c82bd1d8a08cc1178fbb0c0e1b0c02c802b005222a42f386b30ede0b8c4c387e10fbe260c4cb8307220d1b0e3d481270ab215746a88419015605bc0d382bd1d8a08cc333822f1f76181c2ad8555209a123409d815d0bce1acc3b7896705c601244cd847917e91ace71c89ae8bcf25e44b6893912ca258c2f389728c0f25dc4ea876f08670b8c4cf441982de02ac09381a70ab215746a881f50ce61554219904d00b200ac0148fbf11521062219c1f5024e05bc0d3855d0ab619cc2aa90d7224a12340188fbf0276106641288271036204c40a8817104219ec25c85c505c61c02182c6ab0ef905be0fa855d015644e2093c0ab03ea15743d481270ae20f5c333865f04663dd2093c127108221d424783050aba21a41de8edf10ee21c42ac8d5101561ea42b8823302de133c6e3412790ee15741828607024e22ac44b82b31146067c45080491f2e39fc4528441114d049e09383050aba1ea430382b312da0ef40468ec50542067c2ad85590aaa196402481b3015e3dc435286a1086625c2093c8770aba0c140fa86070156049a0abc48f13a5049e0cf903f01fe400c8029097137e1b0c0ab84190092049c35986a7078e123c057808d1375106624789ae82af067c4af808b02ae012409386b30d4e0f1c0574127824a049c84280e9021a11044b8415792d626bc074867b0b320bac0ab901d0d82269c3a686e908820f6420c89a492bf255c49c89490b320bac0748049173e2ea475d8bac8d8725d484883d7135603a40248ba48c0f22b44af887313aa25dc0cd80e9091e0bac0ab86c30d4e26e41de8fb1015d179e183867b0b8a11e4303430583ea1ea405583050cce197c2f3855d1fc615c24e7c49f2292338c7704305815615c40fa8827060a123c403430583ea21dc41183051002135c0559003200a26fc413808121d60464403881f10260bac0868fac937f0af47594207840e43ca4c5c199100d1e4e3c990f2931326ec22a89ce930f255c49c82e3128d22a633a86670ce604ec235816303292266407881b08aa208243bc55d098602ac0fa91388e47446c00c448d8cea19cc8928ef503b10ee67288330821319fc7c440ada07e03fa055c1fd0a2a07d40ed866d015a424c24683b90a6e15ac71f80ab021219664d68f7d10cd04262ac855d0cda07f405690930a6e12342b581db03ea14541dc8e3f0156252c7708d5100b20cfc2938899089a1964454858704b62c6c17f81f3053a042439188691cf621b476f88768e470acc024897112da170c391489990e601244dc83c1181502ae02c855d067e261c3f485590aba3544770844d08021964454903f0b0e096c07f8b1b05fe3d340558d8117f22e7413e8898930f15742ac8d51078e3d321dcc1fd03ea15ac182855d0ab235447a688190772206a454c66d0cbe0a6c80b8f2890b703841fe482b892a18fa414cbf906923672246c1fd015a38fc2274305902620941598800821f0acc52a40ad8ad63b140fe81f50f52199c32f810f060a02b4749848d0bcf08cc322448d893e041c842900518c602ac5ce4305821e15742ac8ec503ea1ea4333848d1d26205440788011036204c4038305021612e4047819901d2048c35686b9025604bc4108d51224d12362ae8ec5104a206440a88011036204c6758822821f15742ac856b0a6e3b140fe85270f5202b42f3810f03fe07cc119822f091a3d446a884a11d723d34055902117f1123641480ab178e2fb45d982351dbe1f642468948905336145f98cc519d23b7c024823512911b36870843e821f15742aa8977021e11042db89ad137227544df83c10b3a36d22f3c0ad0aba15ac76281f50cbe155441288151002209c40d8813060a171433d8f09097243cc40387931f7a1b343018820815b15742b585371d8a07f429381f50f5220ac41480ad1c5607fc1178cc517e633a411a885b00922162056c0ad1fce179c84848298aba15ac29b8ec503fa07d43d4887313a220a471581ff045e33145f98ce9009208d442d482b8aba15ac29b8ec503fa07d43d4882b1c5608bc6628ce9046a203a391c3c10e4512360cf855d0cda012471c867b1ce230544c3889d13163b841e08feb08822624080848d01d622a271cc049033e26444ab8e391375427601391149e8f08d48984e3f8a2a14dc2ac855d1ee138ae2ae8e2b224a38fa71cce3901160f047a3476b8cfa429a32cc4a11ea1179e2e2867f213a179c4d1879b0ed6196284ec67f07964352087c95f021e26e41e089aca0cb0cdc01d4a558cfe01241e58a5502f2) (q (ReplayFast.packedGroup 6 0x145c2e945fd9ce2115c22d8ad70bfa2ca4793873f0f1610a452d8021166e2ffc75f8b109a8b35146634eeba15e19dc2e9c5d309e917f676684b9096212cc4f684510b9e2ccc50785fd0aba19da56bc96109a20edc7338d5092c30edc27485470a86258422b836715ae3bac79c8e71070a12e425989ed093227ec3108551162208cc4984eeb89d22b5c1c284b1076e100479c8a0f15812b5e7668e71097212dc5c78b7d166e140c2048f270e821c6c56b8e8f000200741968a3d20ea2d3a56bc34506a62d3c8638a3c92c3150c2a58ecd096a12cc7758b8f15762cdc7a28443088232844f383c706a620f451e8f1503f2258456b823515413d1659b8e71076e3ce425a84b313fa12a420a816714e53bae2a38e71097212d425884b31e8a27dc1c28a0f1e9a100420e8b2913ce3c9c1e3873f107a1e2c3d68eeb08761e1c2554f4d894e12a434190469e8b150c1db8f3989a215ca794c3c710790d2e1a58b1c9d9b149c1db85708e7b10545ad8b59084a298a2a0c4b9096a01942a08364879b15741d84379886a2d62010ce7100423ca459b84e306f62c848008b2900da3b3439f878b1dd61d0439e8379097212cc81483cc9e53008459584f7870e2cda010c02109ed3c7e1c28b8489ef0e141c18b8480433c7c738837909ce138c27b84b11e5210247478f27003a007c3a0871b06560e141bb8a73169e285451e8b6502ce00840368d510032034477a4f2988de138c1c283771e51008625c84b7004200bc1968b4e9d1f102418f8e8f1e4d3ca65c28b6520022df2793c4b5096e15ec1ef4f1f8a0e0e145c7437989c61384283837906a60d441a28a39169a41d487c802f00b2284c1c1837717062d8c83e8efe86f3141c599834b163a0d5c51484e11ffe41d40178a0f09ce0de402c809700ee0694751437989c241d401790f9141e139c27184b11e3e2cac80280bd1dfe439400c813f06f23a5c5904f1f89c241d487c8a0f09c612c41db8ef5200a025c784c55d1cb93bfe05e8fd09deb3a5c1d4806d08ba065405e80809dd7059c0b58a5b17fe2c42766c57b096a12dc1f383df018a03342008ff314b53aee0b38cce9d6701b400c4e719ce22cf2750c06700da3972195c4b9096e0caa73fce8f1cf712d425b80cd07c139de012832c9ce30e145cb4e6d8c4213fc2a94e6b837613847934e538616174433b4e51833e011c8254ad580ea2b52721c3d3012a3994715c0391c5538fe29a853109e938e6345855d09b2060c1d94e339c660762715c525067d38a6497890f0b3224b2650c4e909c614ea64ac58b04c532266508c8906fa325270ace6121520dc22c4c58d0b1219da6dcc5d30cee163421f4db59da2146487080391cc936c62ff8ea09b4b160c2c086769b03133c7424d558a1216ea16dc60f05b508de04782369a8f1a2c1ea8e848b9717342e584f49a8b063c1d94305879e1574345857481f30c1407c4d43833e3eba69fc6810c7d34de1e98d358aba34c634185728d53140c265857d0d51346e19d90c31207148433b460b89c613bc30542bf857e240a689c967135d20a64148da4993f2cec12185692185182e3059134913322647758c9e920725dc481859d12112666171899899d716141fb491d923a390c4b748999132380a671c919196325ac17489ae993713ac870499b933634e46ad84151895319625286469893199c32d856e988f199c32d8c150add306e29a85310c11305629985370c1103ee29c86870ae903d607d800301e9302e01284f903d214341a790309813221c47c82e711d12ffe27f8e76852b036414a442582ce10923d2c6850f4917a633f85e89317067c4c547d38bb61f4a5fcc5571e712f2e2e98fea87df18441f74bc78c1a450a5d9c5db22190fd62928c1a873b150c1ce411382260fd25d2cd1b1a220d1c689493b805e24ea5c8c51f1cd92c6e1d0909693ab0dec6c849cd835213624dfc0bf0ae126e62a1836c933f00b44af48999c52102c65246c391321b0c6aa499b933631442078c469337104c2088d3e932f147c0e9498997a6346c0f18cb0930f346c688835517a5260e1aa83491c2925ce62e8c6d081231924afc51f03a922a64548415081636e2454cd9d081a3652212c4251dfd22666aa840d082a34da3b7c76f1a6a22645eb476f8ede22641a28bd88edf1dbc5ee4899869a0d4c6984877833a3d12437c6e9089d216e42d8bdd1a9e0d5469a485b90b60d441ab8bd690b72f8c1a98d3a9043360c7c380c31fa243823f0c7e117c62f641a38bd68fc335141a783551a611f7e6c98bf306aa36c23d2c49f09b11e8600f84150f551e562c8885a8edf0d246a1475b9a7a351c1a48be48e9b0dec1c28d328e731ce44294709a23a448a339c6750ce6036c1fc47019936102464246f1887e113a361c7a118911ace22883ed089d1a46106813905e60b622f3c667027a446c16d459381ae164a127c513049d12062e282a7058f19fc348428b8cfe43147bc4177851605dc16344338b2e12047d344199ca63b32141c3c3134500fe15985c3021a00fa0fac79d0dd1071601381c482df04347358fcc824f0b8417188ae81571ea411980ab0ae20edc3d4812702de07d433385590aba35443038e930d6621cc43a867b10ca21bc42c886910ba1814171847908aa1664384862a83eb1ea4119843303ea1ea4055812702de069c2b883b71d26) (ReplayFast.packedGroup 6 0x38aa0bdc13b034e125c0b641758b5e169c27a4021896a12e426880211369050e28c833a804313dc0ba84d1004212e425b8143088a17e44eb834b172a172a0a1c175092a124c26c413f828604fa0bac52109a612dc25984b909a227c401085950cae05d40bd8651076e27647158435054a109c221887d13f20ec42e5803d22220a841568bb313250ec625c84b5096627dc7ed8e2b13b21ff486385190c2211a42328f871b6a20bc4ae900d0092287c50e823514410a9601082a50bf21142152c4d10a4212cc25c89d90b9641d427589ed096e27c421d84d3096a27dc01082a50b6618341e342a58a42134425984b913b238ac25b89f1004217ec5d983b110fa264c152897c8a4312cc26884b913b212dc4f880210b2a195c0ba817b0ca221f441889f908a2375c2eb8521132520c625984d10972276401085f90695134e010850509c2134425c84b313b20d2c83a85ca89a313dc010842709a600842fb84d108a120b625883b290133e643154803896a12dc4e1473d8b06161484f4689828a186416b45fd96fa102c59b45f58a323ffa2ebc353069a2c722e5c5cb14e22cca2e5c35106ae28a227bc4f70bf91486156911089b316dc010434b8a420d441a544d3876e399a1d8cb0306a22bca09fc13f00310da60c483a908d900861db8369076212e425a84b3004227dc4f384d31cba025c79444d3896600841d884b5097215744fb44b1831e10fa1e6c18908d9008626980208757183423640219ce212cc25c83b1075600844fd859d097212cc4be40eb828a3cda010c3b107560da47388bc70c1a0084236813f096612e445b840110fa1cf4075810114b5008625c84b3076200841d5860d096e27c421b83f1078f12e425987fd0962276418e86831dc2283c33b43ab87620da425c84b7096613641d583c713e227b44fd83e909322b621e3c3c7076e00841b483cd07570ec41b48ecd097212d425b84b3076e28044fb89fd0886279c4408a0507563c2226cc3b11ce212d425983c709b227f42218a050b3225fa1d5c4b3096a12e44fb8097107a01241d544d987620f1c73884b90966134c4f6844313f216644be44d3876e00841b483c7079b15741d6831710750f1e25b84b307620edc1b484b913e227841e68e5d012e0f1c41b43cd896e12cc25c855d13e10ec61b484b9096e20b41d884470b960edc2eb882d06d212e425b83cd02fe060c269846b0cce39744d943cd905a0da425c84b709b221e443d83c7079a200a26cc3b707621a2426c8369105a175c7de85f5097212dc45888b5078e0f3440445f58762175c7388689076e3ef41b480eb199e1cf452d45d7905a0da441843b1905a0da425c84b70bea20c424a84930762172e4f583cd0b950ec61d88e710b2e175a1d8c4b9096e27cc4f1855d078e0ec441c45d79ce212e425b89e513ea0f1c2ae83b10bad20c625a84b713be12dc25a84b913de0f1c1e688348beb20b425a84b70bea277c1e38fe1106917d61b483b70bea3e7483f45f58bea20b641683691ce220c439ec38308120ddc39e483186d220c241dc3ad1cba10d419a81890c2211b2418cb2106f62cda416c441105a2692308c6110c2a13d2416c441097226c41b48441078e15741d8881c86d30da427bc38309ed0da61b485fd9e3e2caa2fac4b9096e275c25b84b3097227c41e38fe1105914865a6834516650e9e2818e8e86d30da425c84b5096e0e9c2fa852113de277c1e387ad106917d625c84b7096627c44f083c70f5a20da290c45d08ae0e9c1b48e71097212c425b849309a6125429085f513d6275c4fa831d0b2e283c58e89f3069a14e451487af00b917d61b483a708ae124c2908e7108b6134424a855d096212dc1db83b30326025c33b85ef0b96175c1e389e50b2e278a2ebc83b0b2e20e22e5c9db078e20c2290cecd1ce212dc5bd8b4d166610241a289da874f0da418c84b9096e12cc2eb845708b617d42fe89f1074e148401084b1089e172c55e45219d9a39c433185211ffe25822fec45d08b6115c1b48ecd1ce212c426984d10bfa0ea41d3852121f23ffc0ca8961941e284400e8a0c8a4312c428c8521142619da2fec4b10676346c28c8a128beb13a41b3833a8baf0da425c84b5096e12cc1db89ef14020e9c79c43ab87560acc4bf43ab8cae05d40bd86511cdd0da61b489611d2d0da64b0845708b611742fe8ac106d217d426984d1142a3b345098319004212c4727819507520eac21f8db90bad29c61a98a389423140c5088a0d06a63a3a50ac319004212c41c28a151dd517d62fe85f5085229c41c28a7294e32c642fe8e7100422b042fa844314e2126c281845d076e007c7478385068a0d4c56b87ad200a28b256bc5190a762b5c0ff8a0c95af10f421d84b115ae3bfc51e4b199ce217d4538849b08522b0476689610bfa140c2588a1314de007c747834506a62d3451c843d1de929c62fe845714e12b5e2ae8ad71a8917d673885fd08ae17d42048a71870a2df22fac5fd070a115c5be85fd1ce20e1479387490d5629c4257814902d6059c58c8a73003e09f42fa4a719e4e1cfc3c5857b0a061874538859e9e1712cc4ee4ac192c235422fec45b08ae258418c8ecd004239c425885fd08022ccc5078b29081a296c56084d1092e417c1b88eeb8aba3baa560c5fd0802116c4b08d51141e12c42ae8ac095af10f41d48f0a8ba7))) (q (ReplayFast.packedGroup 6 0x1ee43f8856909421fb409787eb07270d7c1c9456982a61efc2cb84e6841b0c6418d86050f79054e18b820d0ed61eb43f9819d0cfa123c02d87d906320c6c3f5901b06621d8c3b287311d3a11543f880eb02a61f8a273c12f0fd508360a4861d002a1a2c09787eb041a02047f085710ae61d5c18c805b09ce13b435f85690fe212b41af84471a9202ac29d46bf862e0c647038de706fe38322b4c31706320c6c12f872e841b052400a83d5010104be18b83190aba0f3c1d6405b8fb615a43f5805b0fe604bc1df87e8825f1fec10687bf06360c6435f80eb0fe204bc3fb805b0fe619f4175819d08fa3b9c07487ba8d7f1afc02dcd4700b51afe3fd820d0fc61fdc3df85690fe6406c35f420d8ff61efc2b487eb00b60834342888f0fe20d7c23d87c5093e1fb41c9c3190fd21d5c1c947c5862e0c644e68df11c1202fc3e28c1e911f12543db420d802a1fec04287f30ff61efc242819d00b608343f185690fd60eec26387651d3a1d8c3ac81310fe21edc24c87ff8fda3a7c3ed420d812a13cc00b84e7041a0bd411e8ee50376071c13247fb80b61fe603e84e703791ede18c831b15b1189e7978f5480b7157c02d4395802a02043db85970fed016e02d87f30ad21fac1ca86270fee1ede3da876b0f7e1fa400a808305f2191c3db85ad08821fd44a587bb111e1fba3b5c0150c9f05240404627872a016c3f985690fd600540408597862e0c643dc87f10fd20d7c23c8df11c120c7419187ed08821fba1cac05b01f61fca1c9c31d099e37ba07dc68b1b01016e3da85690fd60ef427984e7062e0c6418d81a30ff211bc3fd87f101d61f8c1ca864f0fee19f430283310eca3a743ba80fb0726016c3fa81530f7e126c3f685b30b2e189c1bf8dec80b70e542b487eb01f60e4c26187b5077a004418b876b0a721fa41eb87d100b6012c60b476b8d0e15a426183d70ae903ee3fc846f0f6a15a43f583bd0346193c3fb867d06621d8c18d83190ff61fc407587e3011a12e43b5897b01f61cbe3f783230fd103ee39587f50ff211bc3da85690fd60ef40d1864f0fee19f419887670d62130c18b831b0dd21f743dd87e907ae3c3407d87d08e570c5c18d85c50b861f7437487ee8c9f130c2b483d71ef50e563fc846f0f6a068c2b487eb077a02341ca864f072e1cc47ab43958f6a15a43f583bd0ff211bc04681a30e560e2c19883b90ec61cc43e283948e571cac39787310ed240e41cb47fb8f6a068c26185690fd60ef400a808301021fec1eb8e848ff3130c2b487eb07ae1fe23fdc4710ad21fac33c865b06621a443b18ddd0fc51fe600a83191c2e1fc44d980808f8f26cc3f847c586921fa23dcc497136515a62b487b88f7b1f8c30180eb0fe11ee618b831901420ed20c0c187030205b2080c7b70fda0174080447f862e1ef202ec47f08a201742fc87b913611f0e6dd835517e91f0618b83190aba0ed23dcc011078d0176008831706361ee43e08e111c5a0d2429c805d18511f0600883170636102470783450692389480f8c248f7b38441a48dfe8f730c6c6fb80171bfe10340818c8488ff26cc23f84770ffd1ece2ae83ac82031edc3f687c708fe0c5c00b81010f661eb43e1831906360c746f88a79089210fc0c3835f1f461f123d9c7b900221ecc02c87bc8f6f1fb400b80111fc21edc3d987c100b21ee408087bd80921ef43fc8c0f08162ea23fcc40708062e823dec31b174e30942088c0c8f6f3f84008805913663f8426887f90fe20c7418c8477181e37c41af87b700921ef23fcc01706320c6c3fc87fb08ee0d7c70d8df10816040c64849b382763e8a4d8c31d062e37f4607834f1bd1264e0508e3088eb1a042b884750add25f627084eb0a62134a4b9c68b1de5258634583d692bb19dc230895c88bf117c0a3495d8b120ff24a0c435085d24161e9857091b7120c23f8904916f00bc02e48b583420aaa458d045053d0aae047855705550c9e8728326913f3e84868889e9153138c80a489f9cc208fa44bc58507f921f62d285ab09e9219643a82e310c921ee17589a08413089c11a853f21160014104487983f63c1a41dc38506f637ca40ec94d04922072048c09701220dc241cc07b20bd20de2af80aa80130b14004820a848702541214835812e15741e98e5c90631a0c77940f59df203d2417c7a90add1ff62ed90788f27115c3ca474583e2416222dc54708b60dca37bc39b1c5501be037839f06dd195e01681f900b9054e09682e702a507d60fa8e748ca3225c093889e8baf08d482d42bb84663c420b9c4eb09ca14ea05bc57b019a0aea058c0b102e602da2e5c37f0e8905de17181768b9322a44b945af89d213bc1338f028b4f0b0414e45218a7215c227bc50109fa140c71744d9861a1a2c2af867689a73b842b744d1879e3d42143c22d06120c2c1868ac309a6136455584d1144a2b8c55184f7144e07741198b0f058a250446d828703fa2bc227bc4f7144a2b8c56184d909a22aac2698309061a08cc0ff8b0f058a236a27bcac3045a077c8448b3089b308bc269ca1b166a2b0c55584d1044e0c3448544d1845a08d455543e58bf23c4a1e3c9bf00b10ec62ab85c886972e1c81a8b5d06fe2cb20a1c4bf0982050a156c0cd081a0a9e2bd83e484ab095462c840918ad095620a840b1aed05de15382550b8a18143c986f70dfe05da152c3f50142) (q (ReplayFast.packedGroup 6 0x1d603a854b0439240e1b985470c8922ce04f80188867068c21948a780f61eda07bc1fd03750006000800701ed228e28d85190076006244ec53509da18440a3488f8c1a190211cc55704710ec649c896b12da258c1d8897090fb26dc4a9898d076227123ffc895113a228c1d888a68ff701a486447f98fea15ba3fbc1f51c562eca3fac66d0cbe18021ccc78709e902be046810d00920e64057471f8e3e005a3f9c51d12051c9e2898027046a0ccc3938b088023004443e47f1802225f23f7c0111f4905d600881748fdb00447594611802218422e9c0110ba5134e00884d2827f004409f47eb8022311a09bc011026d1fa60088c148fc7004460d47dd80223cea391c0110e451f6e00889ce8fb300448114565802215923ebc011202d1f46008909a841f004410745638022158a3e3c0111f151f160088f348f83004477045678022159a324c0110c911efe0088eb08f7b004475147bb80223a2a304c0110c111ee60088e4c8f6f004472745bd802216f200cc011003113d600884f48aeb199c2ba41b1831606c20e2c47903891ed60f88e6a89b312ec26c47b3879e38e2010c02114c91e960108aca8f330084592476b804228ca3b0c02116e11d5e0108b6e8ea70084549473780422b9a399c02115fd1cbe0108ab28e5700845b9470380422d5236fc02116d51afe0108b748c9700845a1409980220262318c1a10f31147e2ea89c6890f0bac24343cb87963d0212ec5d504b9123628f848c8c5f0acc87b462d879e3c82315c6851eb5185e3fe844e8bef008458a412581d2011c09245ed8c62192c317439986461cc43a983990caa43722f1c51b03f23b5a2d6c4351675165e04b8a7c8ad317b42fb86768aa301b404044f3844e4182278c9e9116611f44f344ed8022184c30b8e3e85cf0b9c4bc44e788da119c30684ae894f04642ed8cc6894b12945fd834f1b9912961a483471809127e281831e88ff0d3c6c744778d0e3bca238c5571e790f0e5f8834717ed0ee61a483551b450ebe34385391de50eae34385390c010e5630782f519ad0e4e6ac85cb1a950e366e38ddb1b9e0df46f0438b8d0615ba198c1a121bd0c6e27e8f650a1a334a18cc55d0add0c5e41b856e85c70abc15a89768513155c39b40af8d4202ba134c68b07aa15ca106cd111a2a0dfc68e41538afe054a0e2c35f0ec106c60c68676833b174414c4153819e040616281b10dbe3b0202ec4b7096a0f9a02dc3c903463d6200bc5130389005633286408023054c3f980170f7e067400883b700b61f6424284c70ec61cc402e87f108aa1fac18b87ad002901760a987f3002e1efc0ce8011076e121426387651d3a01743fb8319063603ac3db84990ffe1f8a00bc7f9002900463f481530fe6005402e87f7062e0c641d787eb077e00443df8bc70fe20d7c70b8def094a0c743f6401182a61fcc3f48317002a0c641d787eb077e016c3ec808f0aae12cc02e87f7060e13cc00b801109da0c6c0ce8485098e1d8c398839908aa0c8c3f887ef01d61edc24c81010dd209a43f6812b03b21f7418e86b9199a0a246b4415380ba1fdc00a8fcf00ba1fdc44787f10f7e11ec3f4805d0fee223c3f8801503521a1418b831902a627341d787a50fd60e4c3f6415380ba1fdc44787f1002a1a1402d87d9076e0f443f5845506be1ccc396838b063a1f1424f87ec825f12c41da410186320c6c1d5401580ba1fdc3da80150102020c17c81010fda129432385950b5a054c3f9820d025d054e1ca84e6825f1fd4395805d0fee0c645e387f1034611c433f83310ece1e5c4a585e282031fa402d87d901160c6402e87f7178e1fc40a4810109461fcc0d1820d08ee131c3b486a70b2e02ba080c40102021fa202ec1530f7e0b8c1dc805d071a04bc24d87ed0b3a1f6a097c317025e0f0c3d687ea87871fc4171805b0aa21f62097c7f105c60ee409787f30cfa016c3ec87b503460cc43b18731078611543f543c385c60ee409787f30cfa1ed40d183310ed21a9c02d87d90116017430e80b3049215741e187d0871b0b8c1dc805d025e1fcc33e81530f7e187402d87d913661fc41c687b50116068c19887630ed21cc435380b304921f4422a87eb0aba0f0e7f48702877304bc3f981530f7e11bc23987c685c704bc278420d876e0f0c39787ea80bb04bc0a987bf07721fb4106805d0fd108361dc812f0fe619f4106861d06320c6c1c687b503460cc43b287750c560b8c25343b982a61efc02d87d906320ee424d87f108fe1ed441a87eb0aa3381435f447f825e18b43f943b9825e1fcc33e81530f7e083402d87d913661fc41c687b50116068c1dc83310ec61d9439887750c560b7422a87eb0f821fa40c4818308fe10ac0b6438d871a054c3df807d0aa21f5a1c6c12f071a13c61db872f20350e3609787f3090619f40a987bf00b61f6418b838d13661fc435f87630e6211543f587ad0f821ed43f480890346165c1dc438d825e1fcc241805b0fb215a4278872f0fd611541af838d0e651cbe18b83190f651afe09782f70fe513c62b481530f7e016c00a84f1062e0c640b586bf0f6a20d403e80bf0fd61fa410e87d706be1d6c67d82251bb51afe09787f3090618b633e805b0fb2022c0d183b90fd2165e02487ba8ad31fc409787f3090619f410684c50eca1dd4316831b06320b8e07587e305c61f6a097c1530f7e) (ReplayFast.packedGroup 6 0x28fc6ea42438486289c50a8a2b06a202fc6784243844a08ac67f8cf906a20d5467880bf179d04f611181bd09c6046c7dc850703de07ec09e8a27142a284c51589e3143104f6112822b2206288a08dc223037a04848558083044606f409090ab061a141c27182431e2e02540e381c9043e006409e8fc10ade296406087bd1c6e046c0ca4a5d9286091c40a4a578fd219120c2c1850326030a519cbb3089d28ae50c8a1514660d54515494182c6069c227894108a1292e3db9098948b384c6f58c13068e306251fc01d09fa4482519cde306aa373a378c6b30de128c63de844e93e740b443344a5894a27cc6e24a2b844e33ca513ccf3044e378a511c225045632bc67f8bcf13c633e250ccc07044e2f2250acced044e373a509ccab044e332a508c7f51fd1283e7f48ec4941b1a0c4174a05844e33b41bf8cee93f312ac25786111b81139e27384a893ef06fc11681950f7219820c4c11f04ee21720c1c189030605b24fac16302ba06524f9cdd306aa2ff24f6cdd118020d246e449eb897e01624f1c0230a1e07a400e84fd13c52796148826493c71b3c29682471da5277e7b982d893b712ec0ec49d98dd6020a4ebc5770109273e18581a500ee02fc05d87b9007604dc0ca49cd81aa00624e3c9b30539046e06c811a8fff1ffc45049c5849224e24d8c7a91361270e21f89b38cba19b42b949b18d1615ca44ec00f001a14c444e4283850620624a7c249129d25fe18484ed064525763ce8f191d59252e2f58fc28e9b308c3a68d4d06ee34f244dc8210edd213e1e98e668c2b42cc16a43cd86ce18541e683b490970c8c05b8b1a903f00d40188194901308bc76547f3804a07ac1a7811f0036014a380c5031df9132e20a84cb1d6e127a2c1c159032916062c08583193a103c64145838806101464545818e02328a234c37106de151c234421d8b6616042c1856b0ada0c8a05bc0b704391f1e05b87f2873302dc1cc4569816e15a23dfc0b719290c9e05b83268f5f02dc4ae47ab816e3e3a3d0c0b71cc51e1e05b90868dd702dc8724589816e162233bc0b71b4919be05b8d1a8cc302dc7194657816e3ba2324c0b71ca517ae05b908e8b4302dc857458b816e162a2bbc0b71f7d036e05b80da8a4702dc3e344c1816e3d8225fc0b70f5d12f605b8786897702dc2914429816e19221ffc0b70f7d0f8e05b85ea86c702dc748434b816e15da194c0b71cb10c8e05b8676832b02dc0ca42a78c0a20220c8c249103d050e05b81590aed03de05b821d067d02de1ff80b7070a0ddc81a8b66816f41440a184c1097e02dc0c88b9507fe0c3c07b86eb069612ec25e8323168a299c4bf8b770a061054827841d16da15ec066844f0bba16843c581ff0e7e195c7e383e3054e2a5419481ad0d960dbc1b18b56832340dc4d985dd0dd60d2c33084bb097e19bc3d58601089210a420e884b03220c8c533419187fe02dc07b81910cde226c3d0857b109e2c0244dc0b7032219bc586884f986e416414e484b83fe02da3d5c5ff20a1152e01681f91e450ffe81a8b2316720c8c1bd8b268647414c05b41438dd641741a540b793660ffc05b904f14462c3407b86eb0696198425d84bf0cde1074214844f1602295c2ee86010af62bd40a187a106922be205bd04f080226cc1ff86eb0696198433789c7083a10a444d90370c02050c05b81e515ba177407b832314ba29ac530857b06921eaa191c1e50bba2b1c0f285030a962b3a05bc9b30cde0ffc33090370c02050c82785dd12961bac1a58429113610744e1840101ee12fc260884f109621244d8832314c22d2458f8503016d252e82786eb069610a444d841d138e10044d983ff01ee12ec25f811f1296414452e8a6b028615ec4e28a60938f28ac51f837f206a28c24e2c3491e3a1eaa4e1c9b307fe19bc1d583ff032219bc762829d03e64142334c22f08973ee427181bc885b08bc0da436d8af6402a0c6c4eb0b7104160ef835520e21e2207bd0510a0e03dc21681050cd206440c6866f15c226cc586836d15de09f452b90510a0e06f44be829d08963ea21b6cebf020a2c1c2718af5097a13041b6837f15f926d621385ba936725fc828444b845e0b62216c9b304e2041413989b520ce414452b86eb069610b422549b5936a41424d9c9b320a226de2838ebe936b168c58649b3820a0ffc5774971885a3e12082d0510a0e25c4082905103220a84337829d0bf23912082d0510a0e04140dd49b1948a2cfc1a48b52820b0644150866f020a06fc14e83ab1c89263628381bc820b4144375834b131a09ec1378279136225f45408105151126c6283897114952636828850712e22a924bfc6eb12fe0d2a4c0c5f91f6d25fe213844a92972c344a58a7692fb141c4b8c1f30375252e08f8a449137226c00f801d1431226e52e801b14551aa647582af10cd0ffe2d1905086eb0ffc1ba40f5803e03d213ac2750d51112e2fc844a8ed317fc16046a78ed21a9c16b47ef821a0cc223ec47d13011bae81a86eb16ce0df459c46eb87120e0459145638cda3fa2057c19f015d12567e087c10ae50eee24a89cc85ef158c3f7413182620eec3ac876305ed168e28380f6801315f427f86210a7e168c3c586db0dd600222a5c27b023e02da1f1c0cd08160f8a23ec89b08fa25fa16bc1a30165071679281c4843b00dc84a4145828a18647ed83fb05ad))))) (q (q (q (ReplayFast.packedGroup 6 0xb6a085c0630d062b0c15e810b06632a8c6248fdf0fe212f4320410b9a6e0694341844b12322a8c3f8882f0215091e0bf8187048d0c963ea892680c715c41ea80630896248a085c9070fc1018e7778ac30ae20f4c15e844b0d0e214c0d0882f12162464493891b0fc2120c33e804586420aaa020c8c30f921f2c42188c711b2235446788cd060e042c33e84b30342438c047855708e2120c1ac83310ec61d9446882ab0082011439886b90e5a0d241928f051ec604ac06488d306ba018c1b0800b0d260e3c0a4812d1e661864464438f8d2e25ec1c785c70a9e1b22128c251121d2b1e48989251f96248a561c1fb1583264422588ca948f1a0c3224251925a24ac128892e93af157c4cb49c980ee00624ddc483124d26460ed81b48c77178c31d49018cca291a47fc367106912ee11684ba877f2494486892712360efc12248e193ae219a444c30b0f7200640ca80dd053d212644488491202238424388fe920f056c07b488d935e26ec4c889c908e2255a434c86710d221c2439c90708f622322d9c6770b650b8e1718ac1056221ca560c977056a217255ec55f133d1f7e6888d1506fa3462391c7230032036c3e84641802219021abc7df157a0d5c1a98d98957b2fbc1a88bf69557129c2274a4b89c213ac2d94a3f82d63c4222ec06d08ba0dba4ebc2b51359242618584f50baa162c78146298a920c8a225c44b0c5123966e78c0706aa378a428c8e510a20acc484491d9a562f541aa8d208c9b34ac5ea81e3196518561a48bda8897112c1118ab30ae1112e1e986150896046c1118a3f1c8602ec0608abd154631244eb8141037a3b2c270833f067603dc21a8fc302b21934361842f1239275e03582191496275a51fc0bf0c2a112c08d8abd18921f841118ecb19ae32c230aca3f0896046c30a4a3f8896046c1e98abd0cc334ac69084fd014a076c3308d231c5632cc28780bf17aa00741aa80232061198669080a503b60d1c51f80bf17a918ee7c381bf045a069485e86608c2b349c69683851a41179e6968d2506fe3482225c44b0a42088c2258aab03de3bbc15b8539154631247f4863b05fa0c0409c81a50176151451885e70c2918ee2ac86870fe23124777822300223a048768545037a05ac272863a955714e4513cecb142104c64d189af1356265409889a888972af42b8822308962af48768aa314622b046248a27057a044430a4a27957a2b041118a2707aa080c1808aab089d2b06111844b144e2af48768aa314624124341856f20f605ac56082bd05f60a4416d4ac19e2a080c17d829505b52af61118ab38a6e06f2555c1bf045a01dc0ad87b7146113c645e84f0954b375c253907a952b14cc29b85db1cea2a541808e7500ee006412c82fc952b1a0c25e884f12c23d0a513c223017e42842b8444b88963bbc03581c9012a351c1118a27010907e60fc89be8897088c225415782ae22aa549c5d505352a262ea829e950314e415e4a7d8a9a13d2538c06d076926de8568ebe8cc3146c330412190ee228208dc121136e046a52ec309064608961b18224948f15342e94185a14206147c38d83129620840d28ed11d42021214cc06d0532274633289d090db113c5d98ec482430484314c2230369085e85c8082824304844368571076e07ec0f882231d9628443d4856f0cba085c523868b0c52048401e821721723e4c3ee8fcb14b921b64df812090d3218c436885908e221a24edc02d13b5279603b87bc93a315342ea49758f720af2123c6eb010904861118a0d0236088c090868714e215ba090c2230f52085c090856f0d1618a45238571076e3e4c87887650eea25d41238e5712ad25d64099137104d185617e8ebf0c2a13944f2496d92ea16644e848b592da24e445a885c90eb255c43a88b5137529de4d78a6b92d616644d64121954615c453581a5042e046c111807702b628c475f81b50f72138409086611fd241323fcc6870ff129ae111811b14d629c60908ebe94d715bc34183008aeb196c2ba4a61837a139482b43a987520652166ca61059a2582533c6771d79051e51886eb028d29960de84e109ca41a419f4a61801a3e040de463b85f6296413282da8c6f18dc31d4a31818202ec0ca4a2b8062075a075c4af095610740754217842e3a6408d4a2394b203fa329c5db089d184e4d783c513a5085e77982170d1615c478a8eaf07ad10ce20885808593160420a8e26844b184c27a4217842e07c47d08224842f20c41d782168477068c21986530991085e08d82231de61a2c18082fd0592085c5118203039208ec85d8a27861a06945184a2383de0af4732818f053e19747794257930a26b412b8866943306844004131890604c250ac0110fe9284e20f8a40940b036c76a463b8c760c8a4f6c9ed0822104c6ce49ed9b2e10546df49e3881e319a4b0c7c7067d17662ec8c8717560d2464645d98bb20d541a38ba28bb32e841a78c7e8bab17642ea84f4869b126423243458a8e0c8a121c6b301c5089e06d842e844b15c47798eef12c1046e111811b036904f64f6813d17fa0d145fd413d869a0d4c6e2411b844606f476584e30a0e048408d8fb9027a339c1218fe9044a289c52385df1bca089c67a422b9cea113a112c2250456340467f4243827a088c0de84e302363ee428381db014a090c48289bf141a35448568cb1140a38ac5138a151432) (q (ReplayFast.packedGroup 6 0xc9422184af131d0806100903c864b21f44d5430da27e25da180c7e902150b263418fdf18922a8c2b784bd0ab60af413fc2330c8104c6020813105721a0c42784c305420af47f485390bf617cc29086670abe335c1ca907b076e0b7417c846f223a131c3b386f30366134c16484430fae21a41d8825304fe03a43ff42c9889212a45e586fc82630ae4110804100f201f412884c305420c041e980bb01820af434385390bf617cc7f48ef30fe23124551839d21fa07bc11781b3059a04c40c380930cde10d422184af117604f44b789c1114a121c435413181820edc2618a31109627e416c811708d604c4164865086030ae429082bc85cf0b9c4b242cd8cea1c8a093c12710f50b2644682eb07610aae1178ec31aa9089e09f80190956089a144ced1086a03dc21d800f085e117c0d8425184660102123c7c114f9088610089be80e301c4110413d9c4e0b2477685808263130c2528130811f224c25540558f6e10d401d4045890612144574041889604f48698055027a01043418ac1008a0c2c04783d50ad6194c0cbc7e9064506160e38eee808b04f456080450896023c1db83d50a9d042e3418246811f01043418045089615cc42787a91a2e17047f08fc50946333c047885680ab04f422590d3027a0104341804500aa2b042b883d51fbe15bc8498b1b089e2a94228408f8e76310a02ac0410d063bcc09e80410ae2112c4c8804507aa0edc0c2868300aa06fc803822d1892276c0854055827a010456085710896264402283d5076e06141e986830406015419240118a721a0c5518fdf0fe2284425e801080830104777899108960aac020808f1dde06fc6a380451322112c4298251076e0eec0cb4251889601046a382511dde178c42990bd051109460208eef1322112c12882ab838e232a128c08f00823bbc0df8d47008a26442258571076e390c2278185032e0cc477781c90abe112c12882cd06021292128c095061a069485587bc832f210c46b88d52256231a0c2c8cd10aa0efc495408f9322112c1288477008101d6715851917660cea020c361027a0114225804107aa3f840d4868b1cce061403a81971e361134249845310a6242c48d8f2d123e22444908803060e023c2ab8397021a066435d419786161a2c0d483d51766176c73a84410dd2146c35b87950b2214dc30887c10645061602083d5027a01142258739030a345c3d48268830b01041ea868b1cce112c22940759da2431c7954041889604f4491807500820e3c42981a1124a249c485891b0bd243c4241876305561cc41908f631e023cb203ac44b008a0e3c020830b06c220d43d683d300ea14640c288211b063e1c0cb81a512960d045d98e7507ea094c73386790cb62a544ef8923099a1d8c37f892711223f5c48b424f86fe365a0c2c54b176617d2020c13d008a2644225873910a606141db83d3077601020c2c361030a146c2384185889604f4022873906c2264405285c70b82364c0208d171b66331422885010a661ea4200824f17e6008c0c290ff1d55093e8638d9f049e0dfc67480751b4d171e1b087ad0a3215740c244718c763f0c0ec424f846a093a1b0c13d0896434c2b88045137e112c09e83d307aa171c1b08e2b124624644938483155611c22e3c13d0ae20f4c1ea83b7008a264422587390082153e1dd885288e31f0c6cb43bf925a1b5c48a4331807a0cc21ddc92312261b5c492438f92460f1448c4361827a01142b883d5146615c402283b71582080c01e813d07aa112c198cac710a50c966248aa3105e25845d242fb8b0e355216dc5871e0504f64c8844b027a094629c88ca827b01145138ac0821720bc3f04045808a07bc56040638d0e1fc2022c10b0d06011403185330a72080415e830b027a0f547f081a91f8a0eec2518821089a296437487d307f904f602280630a72042c341813d0fd2091e89e8cd6827b011415080630402042c29c82bd027a15ac1db830b0d06149c22589250fd20c8c2df82470e1243a44914247808a0f4c18580630a66069448389ce827b0c2c299844b048e246434185331f8634d419f813d0edd091e341844b034a246444d813d8f5215ca085c04500c614e429982010896042c185824707aa3f840d48821207630b41288919027a0b36192890c84a33c6c4e491410ff9091e03180450a7214dc29985270542112c12883b707a615b42b5892510a6248c0d0824721d216fc52e90c084a3018c085830b008a14e429982010a4e0a84225825110a60a26486891912460c941808a23078a439c63a42519b063e1c22581a50bd6165c41085c110a6249449181a121d216fc37889c88217011454080638ed20116777844b1586018c185810b0d062b0415b857107a60f541288709105e248c4858919124a224448d87e10cfe121402242518ae20f4c3418c491fbe15bc417855b05121f841284289834a241c425815d0c89094622589188217018c150844b04a20a2415b908307a60f5448c890d12460c94085428984a20a844c8844b1086236444188c50ae20f5424388d484a3018c5618eef089606942cb8ac1056e420c1db83d510a624942f48923034243c43b187311232242c493891b1ec6120c15582891e5a0c845bf891e848f0944085c9bb077d018e15e8ac31dde018c0858683066215c41e9868308960bec184882f12321f8453282cd048e) (ReplayFast.packedGroup 6 0x434414e42cf8d5225aa155c2e3108e44b447b42a7873638d483a429d8e160c8a149cad50d124032147c7070f0909fe47088ea841f3ed410742759fbe1f72134c68712fd00261398008815f0f04057424d82360932125c11b0f6108ae00f84ca844f105413a41f9845e42ea0fbc5610799073e0df84ba8243078c3674115883e2a2a088c3250912230206ec8bb064a22e2049c0a3032902460488385222d02466d683771b6501c603882aa80ab20744774041903209244a4402d805a0f542b88041008b14e460e4041805a06a41ea9089018609a42ac80911a8e092c01682690a2a3dda016c0dd0d0e010401680930ba20c2c25e81cf189215bc2ad827e805b073c04980dd005a1a1c02a8041109e15c46248ef30ade156c022811502221f12022c5d11e060edc185829f1c56267c4af807d1f3e28c409585fb045e08cc16a80451812194476f8d13009a29142ec80ed01d22a62022c4a51356011409041cf81ba024c2e8802d008201e42ff81858f720a6a06ec02d00aa024c160822a805b073c016868701260c2c2e8804100fa02ec03c87b90182065406e87c5044e15bc1ce8559189202fc42787f100aa03fc11981bb0c821394284839504ce0a3c075903b067610d422181f7030a07e41c642278d0e15ac44e83228443219c07488a0839f015460e8570830b30d411086c2828f3fb482b4131880e10cc6fd402d805a01543d68093120a0f4c4d98131028e0fd47548eae828f146414e8bb3022a0d0203ac46b1a2d01c62388383070e366a016c093030a00b4038805500ea0a240a3402d808201e43dc830b017e00b44e340718126010403c87b9030a3f7c14e830b0ae228c406e87c5039e38ac09583b7189226fc03e805500e208cc0dd84e50a12099c66b8b8d044e0a4c1ec886e844f12ac1718226852712ac38488f506c6131c3b187590526214474488f28527124c424407181ba0b3c2d780708513141c7714251801a07520abd0890ae100b605e80b9005a055c0ca422785fe13c445e88bf105211f42cc89d28443077c44c41f992de270417588a483ef23bc47a88db0279061602a82c082630a3c14885a680ab04c402a81fd120901560498131056e01540c281f70c2d06160498131056e015402080790f723f7c14f81cb1c5607e43e24055826207f40498131056e1144227804100fa3d2c1498e3b044201e412887b905420614185857118920edc06080bb1462042c87a888902561f6402a8321085e11bc22e80eb044e19e42f48323015619841868650844f089c43a88b505120bac328428990ee091445642278e12282c4e9899d044e0a9c455424b81561d32113c96d13a507e622786b30dd104c6049804100f204c405f81f913661f72098c093044e14e40984227808201e43dc830b0ae2080c7ef8a3103960a6c0abc0dd0f89051e02080790f720c2c81d829d052e1f144d980dd146104c62998093008201e428f853709ea01f4185844f08a239d45d985db1e96072c1cc87c50b6a0fb412c842f0fee23fc255409382ae01040498683109e04c41a6846500f2113c22887b7044e38ac0a3849507d6270a0a3c13102ae0d34049804108ca089c0df822d0d06213c715807900fa07cc1178233028d089e10189b70601051e7ef8c49028d024e1a68ec50262055c2328453008214dc299834d046608bc0f98f150496024c184822d144a2b7c55f8aed154e0b1411a89468127030405d856b0ada0f4c227804100f21edc228807d1462299c1a58227012610ec52e828884970104117823308ca114c1a6807d0a4e04c47c389df0e120efc5058651008a3b7c18683c50c62092a249cd971b420d245fa44719b66364c1c48dae88d734741c28d1088cb055c0ff8453869a055c0988041120a15c45518fdf189201f403c89bf040638ac119822f028f030422787b7087e3f243598e8d05aa051a1e2c613078a25ac4d6896704350d360ab81310d0e14e40088ef302ae04c402085390ac60eac343807d069a080c0df8233045e06cc1168fe90a4231243f884d30ab20e7486b9125018205d42c28ec3001e051c2578464869b14e44df42018ab2156c50a415788a60d34100804100f2055c05d83bb87763dda0abc157069a08040b98d3108bf141c3e0420184020d32229d089069b055c34181310ae215bc5518fdf189215642ad8a15073a0304020807900fa042c228844f05ea1edc2298b1b086a003c1a6814688a7113c2288cc7087e107c740424b9416194412585c512c5112e1bf8da8877f362c6c283851afd055e60e81568777145c28c8451089e1edc21f83ed11450aae6de8d97070a36ba127c0dd0329080629a81ba82af04c4020820100fa26fc12882ab120a08bc5c68ea70ef212ac0ab88f5117a36f41278da886c722f443942ab84a2080402081310d0e3f7c3f8860106c605d415543959fbe1a1c3f88601066305d417d415789560bfc45e815685ff2fd468c81e91b7508060988041040201f44df877905fe08bc78a8ef106610e3e47b88e711d223e40bb88de86c3008c28784f286630b2460488eb1b122fb41aa8d7e859325644c4420182621a1c7ef8f070c0104c67fb8041059204c40d483d5008201e415c89290bfe08042cb826921a220dc3a641319fee04c2192c48b091e27fa098c571017603041db8aa3120a010403e8131045e3c5415e834b0bf6))) (q (ReplayFast.packedGroup 6 0x8ae69e8d611a1608ac62745c79a52356c6ac8d070012337a2e0ca5d022d0d861b088128b5f078c6af45a78ace21c22cbcbc517aa2f9c0048bd08b27164c6e6447f88fe07a40ef8bbc8b27380c6b58cf7001238022c7c38906fe32422c6c11b124916060e38fa08acf068c50c454f94a2040a1e0c3c1010d152e7638a2b047d150e03380a285d30ba46ad451783c632e228ac4b3096e12e44f844f384922552278c55f12bd041627e8104872b30140ee8cc88223064440840dd81ba22ec08840fd81fa10a21b0c9c511bd06de41c81b686af09641ca418b83ba0d820a1c18b028508260ef820885bf17e41ab40098452002212bc2df217d08764f9825682ff141410e414382fe050a082c50f02090c6e036890286230c4418d44cb8d021902174cd39189608ac68342df85be0ba44d044c581fa006225ece3d1b3912ee08d890c885306fc116842883af207c0eb42138426358a139cd0f1a3e09cc68144a183c630c20e8ce49132607421cac211003104fe09f8394892710f422740eb81d6049a11ed00701433abc11e409d993e0274050833c866f0cdc228447f984e077466c423d847a38ac27090da88e3057c238447d996e353c0f18bdc88db077c0f48bc288d708f41fa44658d4e131222fc4cf0261114e03d801881a703fc05680d101a628c211eceaf1c56159c64d823c8843076415b81d485cf22a454482bc813308fc2b3823d0cda199c04c80d50b25090604c8240853f3fec08187b901aa0a7a093c2e7024e19420e8c3f503a2265c01883b485cf0b9c3284337889e108419b843e8867026c45942d1a0fa0b421f5cfa91c8e163c7dd43d78f720a7a1e9cc031b960d546ef42d593322702169cb8d0f2a0b54169858d22250f0e49c8955056621621e0c15f13b10ee60b1815d064d03b607689831bda0d3c70143958c2211b218ec31d00a90c6618c83d684db1574624856f0d06023a109c21304f609bc62a421398fa09b46b3419d8982084c0ce435788563fd207bc3a301ed0a6605b819501ee026c00c429782362462106c68314ad06762608394822f03543c3411386760cf427486d280eb01d41018113022e01d4345856f041a1fd4100844705460bec0ce420d8556045e03a8113005a045c1ab8091079e133c1ec8d511d4e13a42a3833b067e10d484f9002822f01d410182c911d5024623283b9078501d6022811700ea0a5c7624075841a08bc1198507022e044c34580910a6601d41e7844d099e0f64036836f0e160f4c0bd909f07e6040a03ac79f0ae602ac03a409182260f04089868b0ae615647338d51012108361068117022600b4041800d00da0a641e78ed1089a133c5d9873913e6046c22f429993621d3214bcbb30899083601684330106083403683d8841b133c08941ab886e1eba08bc20d022e15ac08983cf0d1600b4229846b0a6e14cc11981f91d8a06ac14c84a100f60fac3dc89d1052e3a943ce846885330c2c81f80810f0e0a62235c2ab08a5117e3ad85cb1a6618546a04453841a045c08983cf04660f4c250807b07b23a9c7528469084205ea1e9c02d010201b426783d887830f3c65084cf1aa20f621ddc11b10a5083608b811315660f3c2678ca11aa20aac1ec4117822e044c34584950ae6399c74284ef088202ac8618d510ede19641064117822605cc345845f0ae5044e08b811307531a1c184c02d060345142b742d1873e0652134d1191b86188c6de426385a20f02123c68704d21e1a08bc0450225027e08b809e835700b42298a5d0cca0c22089c86d022504be0338a70822700b40898203059215c40d583d71f4201044058847025e23da121c235024106de0b380808357261c4754113822608cc0db412f94aa23d2089c1b7005a06ac2b6856b089e2ecc09790ad0a660c0411783d70226091c48083d908d61efc1918611095601ec4538243013f027c832424388a2006409b80fd0485044e01683d7089e1144036839f073602043db906508a6006409b80fd0226098c121412f835600b41eb812f00da0e7c1dd412f805a11441eb8ca1089e15ac1ec841d0a0e14ec2e98519025d06ae0168f73136606ac228844f00ea01c4048883700da15cc04087b70cc642940b1815d198e0ea41e9436985d625aa0d5c9b31ee600b4228844f194201c4048841d20fa3a5c6a8849b0aba399c0d5882d0cc610f41b4819488e727b462e89e318d906de0db90ad0379087e50d8629043d11966cc847f17dd112e139827d18a50f6623283d90712112a238c0fd02b202dc00c446b850e2c141bf8afa88cb366c6de837d1b59114e52e86651f7510ce4a2809087db16a42d884f487d701ec3ee43d99b2e0e046c843d58dd60202020c04111d50f4e7538090879b16241fb420f8abe083a184c5d5042b08540404213842613d210ac06d042a1532151c2a312b502460488d9b13aa364a123c30914ba1994123858b05a90f161be8d4c8783152430d43bf805a0f5a1ccc02d010d0e567ae84f48553007400f8b9c85470a8c42e82a912c50e1e791800f0b5d0e0e06c826686ef109c25742eb935e0bac4504373935e26ac23989a885970a44165819486c700b402f434d827e11b21a2c16102b60652192c66d13a1093e2708ef6827b007c77d40d981b2093a098c13d0b02104c098430d85c60dca151c2af0546218a17fc6810c010b8e2a18344853b) (q (ReplayFast.packedGroup 6 0x6fc1169003006200d44fa4147831e0a6c51540ff87120f1207ec0fd097a36fa07ec0fd1b6e10246cb40fd9c7a10146ca40d183f200ec528803b01323b2c056816702ca057c0ac81bd09ca13844c6830b020603f40ca84010c8e31247dd90f920ae0b9425282970b8e034469640fd80760c2c0c783c081af3414697826f1a1d03461c48d2081330c2c0a1805880e334246ae8ce10012357a022c27304d609e404c403b843202b403d815f02b2034401d830b1fbe06140228363037601d427081d6808b00ec06880ad00f63f7c0c2804502be05640b3830b1d8a03f421480d700e20ca207ec30b0406050c1e34045815a01ec0af815901a200ec34380451fbe1fe423b856f030a123421580752216040a068c5a31fbe15c401d80ad00f6034407e83d7057a0ae4223913b1fd103460af81590b463f7c62485710616040c3d5901301a202ac343847706460e9419340ab857a0b040f7829e8077051c2d18c490ae203541178233061603fc7c2816702b2057c03d83eb085213142388fbb148e1ee4291820f007602ac739806f0fc2344c1c6414781aa0c2c07f815902be01ec214852300e902ae06a822f04660c2c2d1857118923f7c7c280ff00f60fac21484c508e23eec84687b90076099c0a3843309d6139415b83bf015613542e0407187b201c41cf846882171974332866d02150c2e33a86630ade07fc11681bf0616422481e807488db01b4153426984d236346c3861f1b15112e1c88d5087ff107454142e584ae25e430e90c105ca25921acc359111622121acc0e911c50bfe2a490f907fe18441318a9284ab105438041e780fa041a0c4cee300e9026604c8233013235b46be838906fe35e451f8d728133026417f8d650312343408d87a9121a26340da8fdf1fd23e5474341899a1a02646b3811b131a06f42718c49141a33f486040999ada079c6bd8c1d1a1a08bc67281f3198608d428390891ace0bfc6b28d7d013224e413b846d18b102665f582ff1aca02640c48c5883cf35b40f3835506a20d1c5f58d75206635ba0f3cd7d03ce0e146ba41e7805a35f41178ce51a1a079c6b782551dba330c11a835884ab35f429382ff17d611b41bf82551ae61bdc10141e785fe35940f384f9205e1ddc3bd86db0dda1a741048cc308da3b7462c87f317d50d660508948847b2cec73a823c85ff0bfc5f5844b094635ec6b6834906b1128e22582ff17d60d546b6444b9ada35f4225846d95d60e141c48d7501a635e2225c5a31af635b40168d7d0a020bfc5f5825503de330c686812103f208d467242558376138c68681e907120dfc6bc8d7300da400474b808104aa126c47743599ade0cfe28381fd1b610bfe0fd836282873e7c014814302be12fa07bc16101ee0d1216bc46d19b9042e19185691f061eea00ac21905f2005403b850903763124008810a802b086417c801505fe0b5a192c44b1fb231b218dcbb307ea07d217bc6db0e090ba661f838a85af319403b8450816702cc16b85a6802b197400a4219983a07fe0fe81fe831b017c03a40778d0a01dc26485f902e716ac2d284d282db1f8c6244077894601dc18d4135932e3b3c2b74077805a05b4820805900ee11342518a51026a18b4342818d0c160cfc6a88bc7112e1ba415e81d900e901de0b9862d0946107c7258ea7005a05b452881350a9e08641748077057a0d6203bc62d00ee128c20f8e4b1d4e16c43ed854f0d0a0c9419186350c1206040e685d882e716c43ed868506c60b0403a8ee30add05b634284a305f219146248a570a0a06ea09acf2100ee135c34284a30b660be4779816d0c8e295c28283e502e6146c09a82f68b673b2c264458f94a2099a2a7c6850946183c88244c989460c6e32386850c7e1fac74c42e989460c6c2e8422b9912163c64283811901030e11580c305d110c615e87d905810db626b80bf13d50c6e34284a30cd6412431f41178b16065203bc0770d0a128c0b2862b063501de08b807705f21a1425186470c8a10ac0c685090c11045e03b81171d263fa4783411789463a5403bc11708620db47908077057a0c2c3dc85f286db3c8408b86850946111c2fd81650c8619ac1b6443182ca128c323842b0a9d045e79084a3022e111c0b285d106db1fec081854f01a228c208bc1650d0a128c32386451db21744215860f022e113473a83599d8a0f6218ac5fb1f6d0ad628283230fd216ca0d0c31506d904261e78e6681f31ea47f44043821a0ad433e81a1099a1d9c3aa8fdd0f2e1ac421885c30bea41dc08487ef1ef21324163804309f640bc06680f8856b011c15a83588beb04346a140d382ce034a2f9c0bb028628c2105c53f0415174e3ee8ec4863315c434383188b9700b44054547805a44ea0ffc1f303fe01d218ec4cf077d05fe2fc817e83a30c7402041ab9c9207440d5843e829f066c0a743d19782174a1cac39503d2077c5da41a98236248a061c5cb071234ca04bc1a9012e0f4406144618a8e118474b45eb899e266a217c42f086a25722f4c7e11349162e21c8a0484c7162c13183228bc71f1c1a044a1989a12845cd41b18c7218cc0d844f789ee13e427f8e02831b13840c645d98bb222c432345d98cba19948218f6e8b2f165c5f245d580122fa22e9cd5d1856077466d45d18cc63e42231cb1b0fc10dd63108a4480e7037c039846306e9169e2d3819f1045) (ReplayFast.packedGroup 6 0xd202bc06b02d608c4042404f817e0262005c05b06fe0e046fe805b06f60dfc1438df50016034c643400b80b60dfc1bd8df5027a373401681f919ee08a40058d9904ee013c28480570c3a01946b581531bf2161421185ba80cb14242c389b480af07e467b8ecb00ae0b0c1628d6b208a40fc00a897880af3b0417b82ee809f016c1bf837b1bea04f46e68e030c4200b40058d9904ee0ba44bc400b850e002c60881fb00ae02040ae81630cad002e15081f919ee01940d78dcd16662cbc189801b01ce04048048f0719a2076c0118d3b0eda08d437086dd0d3a002c368804f018e032406581c30382029c054817d0a221bea080c0e71b9a380c3108dcd1c0609f4174886081cf3734073827d04e2380c0e28d6a81cf006c26781f9023a05248678dcd19ee08a470184f70c4241546fc841d05a61e742c98d6b01ce15f4080413d805a066a02dc83b1c3237cc1c48e1f005a016c08ec08100d2133c136831c811318f41bb405b9be60e2470f802d107638640d28c9316c2016c7118035184202242058e1d02d637642138585023a290454f8daa823b09dc5208daa81132d8470f80351842387c70c8427099e21ac10a845080b737cc1c48e1f10763864267816b1bb2052401681a51926007c2808b6116be2d8c20a827d0c4241541138e1d1ae21074070859107fa0fec0ce8bc7086a0224419887f13fe382c0cf84c700b60d243b1811d027a032435c4215823e17ec6d54205840a12bc254845114f21a0431b888e840b109c1bb86390c6629e419141c5884e142418a41a596c2034a0cec1630b1627d20cdc23321b1064e18580d282870c2c0a1415589fa0bb2021c685008504263458108829b159c2d3414582be0c2c2c1413ba0e60b9a095c215010d04961c38ece8247057c4a0410d834a279204dc2af0249024e1e7855d0d160eb41d987b30326026c2c4830d083a10dc80c4041805a0102021c60d1055004629c80110bf611d2020c123135a010441b8949060e010c4d5868b041e04242b985270a6e14cc4d183b70972155c08688a100ee26bc53b867b012626a430184790bc23cc42df8a5d132904364b5804313561a2c0848041024620dc2b9831d041e14cc29b8527135a206414b8149033604ac4d787e91d02295c08682dd027608840a6413b8b2a1b043cb86590bc904ae0208123106e010c4d5868b0ae60edc08489a31292024c0e289a88087048c4d688190986068c1e4812b11420c9c4d78043130a12044b5412b92d620642428123135a0f243188866824701047f485210aba0efc0208fe912d615744d18521024626bc2678447088a024c4d289a7135226e4244859d06be0f6c7108ceb1c35048e02080111fd214842fd855d1fc641ea086c12b025a265417a819c812725ac02088191292022c049810d088e2284247861d05d608840aa86bd0e621a2c0838fe90a4204242aa83b713460e5c1ae8fe30455043640c8041052e024c433819f0ac625244b5861d0d16125c7de84d1088e0edc22289a3134a269c0a2859d01de0434689813b02460a841d5873d1aa904ee24486ad0d5e1cc43a587751ec6106c1bf85ec8127252418388190fce1f944b5861d0d1626b453b82050276069c24b8fbd09a20edc4d1855710ce196401f89a7088216dc4d2848901de2e24488826f057a3fec809811901250816450848f0c3a25ac17589ad0cb208840aa86c10d8a1e5c3d38206828b125c179814480871874535821b05ba08144b580431a25086e14b821b0c0a26541798205008625aa10dc9ab1032068c2418fa6808738dc12d829700860d5a102c61d135a010441b896b103226ac53b81a30cb2081416e8d130272130424a83b70516269c2ed856f0a6e14cc52e4205903226ac0d1861d135a08ec4d2820506e6086a102c8191356068c4d6867b008204ec1f7849b092a0edc14589a707d23c0423382c706ba0e6c32a8fab1345010e020865d0d16424c15089ab0d0e26b443386830cb601044d78487114204e41798fbb1f1a081419483b70472010a194c5711f8214cc27a423980820bcc71b82110cba04e47c688670c5e261412d8259086600643dc81b3141213d419c87d8808700b402081db0cb2219c31790f10ec61b943988819134626bc4a4804304721c7c5fc432784320c5e341830885733124341863f0b52134a0b2c16507a906660cc819b10010a7e4d6867f135502ce0d18f3f01650a7602c820280df400422b84ef00de0ff485180da85370e6c18e426f84de325c653837f191509be653802d053615c40fc8c410a7e06bc1ce856f0d1601b465284f904de2eb462881e919160c3c00e83550712328c14e8c8f05da09cc28687770ef60e44365868d0e2a0dbc146831f08ae0f7464e429d87360efa14dc06d194e09bc53a8507191607fc0dc8385193215b414d8519073611ac29d829d0be201d214dc50703fe01b40168ca7191609bc5d68385193215b41ce81b918a229d464783490712328c22d85a10a760104324854a84e713f40f4832f1cb60bb2137c26f211232941398c9906a2322a139c26f04e640cc6474273a11232941a38c8a84df314414b8c5106c6076c0f88c3b194e4224652850f09f214b43bb86db0dda08241178c4084d7076c1b1425f83fe15c2116c25f150a0ed433284b0841f1a2c18b41d790ca217201ac059200a00a401589f48063)))) (q (q (ReplayFast.packedGroup 6 0x2e4113870c82bb014405e83a7012e133c0ae841504aa3c2c386841d044f1a340528a3482bb29cc1bf8a6281b7025c267805114be2d1c5a7841501720dfc5a040bd803a007c50b40b9896a12cc20e845713f9025e02882c9012e02e436f8799082a0aba05cc4090f31025e3cc82c90e56014405c80970dbe0b2c75d8020812f02f425a84b306fe1c0c22b8097139502f60a4816702d600842fb8621044e1cdc20e8793017902e616480510e56034c01082cb0dbe02e40a4816302ba05ac0d785f70c42089c39b80e10fda02f61bf870281730dfc381806d0aa202e405e836301b616f2165cf270e7e0dfc3c5870317fe01b42fb82331d050b26395875707121e6205bc4b9096e4272039c43507360cf428a807309ae02da163caad0a822c82162cb33069e28a2161c4b709660e9c1bc89e0856b10d401d42b3868e127c73e832a855f109401041e5881e105453641e1868e0caa065c8f50492254a028cb97167a0dfc0288b68814b12e425b802506920cb2028c06d0d7e0e245c5805114860a9c05f8b5101a209bc0548b81081639ec34a87131eca42245c940518d7e2b6c1c48b8b0a0201b41578081014a03040288b510736032c22e84e903c202dc3db834280a3007425c84b7004a0d24605832d17261c8434f805103ca168c58542af803a1afc0b3826f01522e042058e7b0d2a1c4c14d831f06922d4214cc2d512dd070e333839d0c0d004e339801307f104e614c833b038604e475a42a58d1615ba14cc0b706790a5e41b8572850f149c004406f861601ba055c30b01550816185820481530c2c05441658616059213ec30b05fd00d6185803481ef0c2c07b426d86160ad2133c30b06d905fe185817e84c70c2c2f1425b86160b2a0d5c30b0355091e185826284730c2c1ea422986160b42112c30b048d088618583cc84370c2c4fa421586160a62104c30b070507f6185830c81b30c2c06c410d861604320f5c30b0689078e18582e283c30c2c51841df8616212a05bc30b016d07761858568838b0c2c33b41c3861619ba0e0c30b0b41036e18580da83630c2c3c641af861612fa0d2c30b07c50676185834a83370c2c19141958616065208bc30b022d065e18586830c1a16820c7c5ff027905a60c786cc81db03b41ba84a481470c2c80980a30f55055618587a082271994112410b8b020efa073cfdf06161a0c0cb856e80e31a0c180403b8736044a004c1db06c6039c03881db0012042c0aa803b082a3c1c16b41558216039c004807103b63c1c16b80d3082a2eaa085c0e7001201c40ed81e903ba3c1c16b80d3082a30e2073c07101ce07a40ee8cd081cf01c460881df176d002603881db001205541ca810b00762eac78383d105ae06d421680e70baa2f3201dc07103b6077c5cc81b5005a00ea0aac1db1d31042e00480710236076c0aa81df085a06ec1e88f07175e138c1bf838905ae14fc7368bb908fe1884085806d02d22eea0aac00900e2076c5df83d11e0e002c1c482d7085a06ec036847f0c4209f45e684e3113e08d474b893f093224f2004c30b00e2076c0f481dd1d32332466d81bb1e0e10b427184e505ae32b40048cc1070a335400583891aa23a5c0d2847e80e30c2c0ed819b196a06740aa8e99085a06ec6ae864d1e0e138c272807100160e241c28d511d2e355c23e81a5873e2e341c190a304cd05560cd81db196a06743c487110f02078c0d281551d3210b40da8cbd0c9a32a4111853f1cd906960ed8f0683431614509419d8802066c0d282c9035e128420a840b02aa06740d041af8336076c783815508123dac0d041a583d6078465d41a18a2e354a0cec5851481066e0ed819b1e0e2f9a0cdc595033612840ed8bb117c62f5c20a81ad037606d42718be5045e2f1429f838506fe0e245ee8bdb17c240040658bdf17b215ec188419b83b605540cd81b5045e08cc073859683372f5c2048f6b17bd05565f385af197d034e01680d0804f31bc0698b9f0e8a009a099c6db0dda0822013cc4501a62e7c619819b18f2009c638802f005a0162013cc7b03be0d1c013813302aa08d43bb8c3d0d1a1d3c1bf83911cc231ca0cdc0d321122e7a069c03d01a60d241aa835318e231e463a8199867e01d41858507067e14640f98b9116760a947718e4907ea15b421d8ec705fe1e82069cc7b0a0200b4622819918f20e241bf81f918ee31cc61e819b048630cc01881ef01a5066e01e8075061600b463d838918ee0dfc639838518ea0e740368c5b010205740b181f90062034c0cd819d039a1ee44fb839f077106766228c7b033231e4016838918ee00c41bf8c73200e076463884e9089609ca0cdc1c7141d034e0dd84e109c6034c0ea4199988a31ec1bf8c7300da30740f9818d913e0102099d10f02a9016e185805a81af0acc0994045808a035a0bec0f11089054e0cc898b108104f6016818c823b133c2138449063a0e8414d84cf084e10d421d8335023a43342fc813d189215a209ec42721964334273866b155218f400a84cb1436153208ec1b11571042e3c187730efe13ec2bd81a10a52167a080c435204d039e01d807d1e9502ae2fd842b021602aa069ceaf1aa1032e1cd8d50819308bc7ea40c7804a144c0ee8fee8153107403740979d4e01b404b8080814f255c47c8249104d02260fe8f76810b133c0b5808880cb1824322405b817e) (q (ReplayFast.packedGroup 6 0x21459083811656133c18e86330c7227842b280bc810b1184006841f004a013c02e8a29003a0e743468777166e2b148948b330b0a07747fa405d809e009405f90b9001a107c2c2808100ba135c02c910b082e06ba02ec05d017e42e4040800d083e12d425b84b313ba27a44f083bf13ce122421c83f3165610cc10d405d817e42e40408e79096a12cc17c80771d36279a027c219010a013c01280bf04d612dc76e81f9153a2adc7a38ad2809f0214027800d083e16142dc85fb0bf22c0c02e8a390e421a7c04990110ce229ba049c1db03750216027800d083e161427e850d03c21a343bb8079801a16e40dd85dd03b614ba028cb6300de2e0a027c5090019009600187990dbe0094271872b06fe1c0c1c490010ead00963cc80510ed600941a390890ec10096028876b009e1a343bb80030dbe1e6484487610a1a09ac76485dd001a107c545872b001a107c2c2837f0049014600186df0f320c8425a84b306921cac1bf8703071201b43ab845713ce024c1b7404f8f32003405b81e1019d0096381838900da1d5c22b804f2031000e001800d00a2296c215802480a301440018799097239ec3a0871b016e2a3406d8079166602fc1978a2880f302dc54680db00af02dc54684b916660cbc76e8a2880a3000c3cc800d096610040128a5b080e2cac267808516220144572858700ae016c5148a4115e6047c42f4057801a09dc5208af280a3000c200802514b6101c59580510e821c6c3cc84cf001a12dc02d8a29051a2ccc2fc90cc804b000c3cc807900a21d043a1871b0e5202dc02b8a8d004a41bc51440258f32064c00684b9096e009414683331666142c1f285f902fe1144226820d005a135c3db816480f3039457280d50206296a001c0030806102c2008079028a014203cc079018a045c052868d0a1a1ddc1a48a73162e294a0b1c1f702c608b4114806d0f6d045e08b81931f0a2ba208bc00d0e6e25c43ab40c5818a045c0c9816720da1cda08bc00d17062ba42828980818b00340108a6f204a29b203cc0c500f2045c7c28736822f02fc885816a818b1dac50b8193146d01e6010805b14d9000e001870d0d1a045a001c00d096a12dc0a28e7b07c20f7c00180c509b615e418f8347069201e450b82df147101e60b5802100b601e20b5cf6d001905163a0871b022f078405b811721121d848378a9c822f02dc0528a1d01b628e41a3805c81b73d9c00640cf8ea642c43b040bd886e066a05cc347171d02a651d8370812f12e425a84b7096628041e789ee811314142b681a5038214ea035c1ff1e0d0176195801d147101462bf80cf00b9013e21b863903f9007e08e800c803b12e425b8e76801b0144006802d003a007c595841301a2296a00fc01d005a003402880d103c9007601680d1001a013c00f805100f20074035873f01123c9c04b80a907122df415a837d16c902a604b8b8516f20dfc15a8b5a803b0034027801f003a0144281803d012e1c343c4831f069202240548199170502a600f804f007a025c1c48199171d02265a58389169d01e603c8a6c809f00b40068051096a12cc59b8b2b0c3e0e04590806d009e1d74044404f80a22cdc0068b2b07022c84036861f005a12d4259804f0113193c248404f805a1d7c3c780d100a21cfc7938b290d1a025c59b800d16560e04590801f14b6013c15a8b1c809f12e425b8025065e0ccc599850b09ba1e44831827b0bba0224579401f805a003404b8051096a12cc00f8b37165628a430f804f07022c8403682a70aa22c740a484910eba1a3405b8edd1519013e00f8a29001a2cac01680510826101452d804f1651007e016800d00a2007c207840903ca28dc5bc804f80b2395401580290289007e016800d009e28dc00f80d114d9007e0068b85012e014400f837f16b601b41538b4b056642245c1404f809e0e2451e8389005a02a48448b8e8153014400f838905663d7c5a74079871229ca027c097071229cc0278a3c80d70d240528e7d04a9018651b83891479015e036806b058d003602880a9166e00340b58b110c42025c0c98a5b099e12e425a84b709662b1408d805700f601844fd8a071406126c3db89ff0436103421983f31651018625a84b3093a272a02bc4b5096624d424e8936801b02a404b819314b62cdc02884b5001a107459482ad0e861cfc394878b17fe2c4402b8aad0a820aec590400d812e133c25484af0c1a18740548051166e13fc25c84b501722c8429e80bd00c200341b2834d0e321dfc03c80870446154a03cc4b7096603040d88079158a10e408d8932817b025c26784a90152064c52d80510966020406080bb137a10345948459022e0fc47fe40b9812e133c1ce82048153025c0c98097015202f4113806d0536116c05c8a170692297a05cc097073a133c02884b5082a02e406d8347069228e451a8155055a1d0438d8507016e3da450e40db812e0a6c02884b5169e036c156873f0f162ffc589816b0575089e05e80a9012e089c1bf8a2f06920d545a0819916c5089e05e809701520c742678051096a29cc5b28a3d06920d545a78b8f07460e8428c90f90436081420e8b7d055a1d0c394854101922aea05ec05b012d02a604b805b012e133c02884b7096602f41d380a901b60a6c4f082c3086a05761bf8b7c8153014405e83a7012e133c0ae8227015229a2113c41504aa) (ReplayFast.packedGroup 6 0x156c2af81d50fc217ac00488fa806700bc01685ff063100be0168217208201d427886870ade00b410b8a510d0e14c429a856b02aa17bc03a84ed0066089401781471d8d00de343802d088a0c02019c6650226087a017c1d3024a242200ececb0755001e0168687005e026400e803302be05640ef8667006e01d459d8e2b087a001a01bc6870bfe15ba019c051005d00762e68065003a400a017c02f0d0e111c2218547167615bc7f4818e805f00b4017800f207e40cc58d8fe90d0e003c032819b026e018c00f856f21f214d42ff8ff10c2201d4071824708d500be0178687163601940cd9033006607fc29885351da217fc54d90f900ea06ac13e846a80671a1c0178b1b0add00be0168037006600bc01c900303d6086c03a8039005e1a1c2fd864700e2111402440718892135c1e7817b0271019633285cf04c5005e0ff802d002e0a72030c109089d017621f83a302d1015e01481ea80a7049c1c64051805a02b2027c4f311ed012604f83be807b07fc269403b839e0752012c08b0165008e1d0833a800300043b8402184323b641c5401f843200b403b8070803727340c24017805e080a006c16d02a9001e1d18194800b1a1c0b9400382b603da000c00d000214140018519000a1e6400f856d0ad62cdc59581c509ea0e0459081e3087600ea002c003000e007c0024007800e0004001800d0a3217e41f287a50eae0a5c3418eb8800f11bc00283890e5500160008003001a141428c85f9005a00142b6856b038a13d40038611213e04aa003c0010006003428c85f907ca15ac2b6802d096a12cc04b843b04da11047af89e7110220f402480608007000c000864b001a17e4003902b1695001e0018b4f07122c72002c01f001a161420f8435020201cc1fb800f01be3c3c52583408003000c000800716662c74002802514510016006904916221e640028003163a007c595814b15e609dc08f8ac50236214c1178aad166e14fc27c86250aa60a3c1784007800e000c006802300a2005c213803d0c96008400d86df0b0a10d480c870306fe1caa01ec00d084e000c00f8a5f00362d1c0378b4106fe2d3a00bc007007a01440118355000200348248003096e013c00b8ad114da2d2c0f4801b16f210d42d6820311f9013e39985f70eae013c0104051801a10ac06881e71d95013e1aa84fd00a1005e003802306aa13f4000800d2092000c00b804f14be2c4c57b8051823e09dc208814b01e9013e003803d00020034284804f014202740dc81f90192080c04a81c90219013e003803d00460d54000800d0a12013c10181ba809f00342849049096a12cc2d68525167600e437b81d9027e39d44f3858709aa111403285b48047000c5a68761003e2e0c1c48b8e800f000c0038b4d0ec240cc51c40078006001c0118a2d0ed6287437b8a2f06fe28f2011c0070e8a000c5478753154211b41bf8a90800f00340118809000d008e00187a5159240cc51040078006001c3978aaf1576287c236837f1561001e0018007169e28f4819872a800f06fc0048133000d000600688791e0e40240ed8809000228e4510804f143a287c003c6e7049900060008007001a202480481a100462a7400d8a968047000c0068023169a2b4c55b8b8f16f608d420580a1129a109c1c48b828047006c56680511569006e2058e7f0f110006000800d101240245998a8d158a2ab459b8235031613e402481208003001c00688092012142482484b5096e0004200801b1666068452083150af22ca406683e70e921a64377802314fe29ec54382711ff1008e00688091e0e076c011850f158a3fbc556401b8002001c006840b00a6006c0d08b7a80a7003480481a1152d006e1aa84fd08160c3c200801b001a202478381db0a1206b4011850f00a61a7c34d877d00f215e42c284df0bfa14fc55a4007801a20248048007002e00145378a4914a6293c028c4fd06aa090a000c00d201200040038017000a29bc524810514a5001e006850901560082002c01714b500060068509037a088c4048f07201241240008b33001a20248048a8d158a2ab40d085d716521b543a38e7a8003076c001800106aa2d343b08a9d15a62adc5c780a1046a0dfc4a68b63073600ec22083be8003006c00087170f120c7c2808b8e8003006c35586e30d3e014c0028007004600040798a7b150e2a84170820a809f00348048809143a288450f8133147900968198798803b00dc007815902be085200bc00d01a23b2c06080bb00fa0672001c219003a0144012801d010a02fc00180171642015c38e8729009d005e00e8003068e002a001c003003a005c02e8085858a0d1c1a48a3880bb003420f8a4c802f007410c801700a302e459b4017804a01b473c8003001a12e425b805104d62b148378a8d113e02dc3938721155a1a64118801705260a140708e4080a300940068003083e08641ae801d068e0e240284003803a00940018b29069228d402d8b7907122df200ec003003a2b3408d8b29004a0c84006850900ba2d64036839d16fa0e245bc84cf08b60774042822f156a016c51a80a50e421a3434c8777018e44a454b8b7b201207fc0c44085897212d425b84b31e2224d4498816312650176001801d02ba2ca2027c54103f22ab200ec04f004a0174514801d166e1a343bb800d083e161425b84b3158a44a4599850502fe))) (q (ReplayFast.packedGroup 6 0xdc01681ff21720194044855d07163f7c12f80870e8a00c40d9805904ea113c015893b066e0ffc746811504660112043d089010d02261df8032810f0ea4032c157005a017c0ff90b9099e0f3c345856f21a20f64001900480b707fc779404183fe20c201ec3b70f460a0a00dc9a3001a00f422a8edb01050036016805b00820194006805b02790036020805b0036003404389ae801b016c00d82890c3a206402d8571076e00344d5801b029a017c0df80891c5609fc14f84cd0ece1be4475844f10ce087402384a71e020dcc5fa408980b606d40208035845e3aba00dc0410d0e001c742400d80b601042af81b50d1600d42228447134a25cc298853500d605542f7800d0c22088400d80fd036e172200dc55f000630dc2568fb50262417c00d40358082016c13f855f12e600d407d81091c2a0f62043c55f05120e2a02dc04103fe157c043838b00820ebc02d4087808207fc23b857100a2042c02081ff08ee01444d580410abe07fc0738477189215c41db80870d2244744d7896b130a12044d64087935e26544b5898502ee26b2022c04504d225e2042c8b707ea01d2041c3bd1efd01fe016836080fb221c124880680f307fc14440778906092a02ec04102360eec02e892680e33544008c39301fe0042037c1791e910116022821280cf019c47a802d08de221c245847b11e623bc40588eb0882211c47880af11da0f3c0384067890a221a000c797000100de016808700fe00b403e8945006e263400f81bd036a13946248a512176020c120806700f242d40f5807700dd01e60a0807880ff01f400381b500a200b41cc80372176007c08d807d000e0edc4c68c490ade19e42c684bb21a601fc0d4811b029a13343b387650f2e1dd449389bb040d01fe16e8fbb04ad01f64c68570806f199c01b855f0a8a0e647dd801f0f5200b44a2807985ca179a037c58f216e0a541488202806f00b42ae855f2082150c4c687a9128a43641cc816100fe01bc52881492092034403c81bd09ca030c01b826480f3000c3ef406f805a41042b887a90cbe0c04133806e80ef02fc10b4045808a0c92011c51d004501ce4a7811080e318342ae8f9b1d020d9c1f681970ae101be231885a80cb0b042ff847680c7157c2ad855d04a2434202ec67d00ba0f2c016880c80bb046c032805d005a043c406405d8236248c031805c80cb1634031c0f90369017602881b480b706d4028811b10aa016c0018e29125a046c495892f19c630ba02dc11b112224b4497890f036a21544a880511255015e3d481b5057a071c11f8053805a07e2028c1ff041d01260ff8202808b09e413b826e806b13a42718034807b268c1de881880730d345429002806f096c104403583fe14ea013c08b016a3b6c7b1401d98ba31ac013803d008a0aa45ce8c6906aa0074387868f006e00d46318c43225200e201ec0450a0e00d4631803d03e6001c0c4403d808a2e741bf8c61007a310c036818c807b00dc01a803d18c5011601a8c6300b600da01ec34900730a6c62f403798ce31741c48c6a806b31741c28c6a804f0dfc630401d8a020c7c00e840104de31741bf8389070a31846338c6300da116c1ce811d03ba016c62f8b9d004e31a4621827307160e44054402783fe022200ec595080231742e4847306fe0e14630806f18c500662db82bf020e09ba00bc5070311000e001807b003e0a8410c801d004e00bc00b8ec51cea43d410181cd1fbe424c08c80330032096407081f500ba048c06c4031854207c42e9402784323f7c017801d054200b401a4017805e00741508219005a005c0138fdf041e00c401ac03521263b1201acedd053900c63f08658804f00bc22740179676005a001c219003e00bc76580030542434c17e82e5023634bc695906b0bbe009c4bb8a610089000e018801d054208647ef9093006a07340014035805a0a8414e4003805e0a84018821921a6046c00e8fdf1e9e00cc3da80350cb21f8487c8002806b00c410c8c49003a0a847ef8f4f0cd23eea019c2190ae100c6762802f843200a60038570803b0a8410c801f05561a1c7ef80630ff23bcc2b782a30ab20cc4781401383fe0e2c88482b88023397c69e400f8196208a003c02d000e003c10b8687002607fc4178fdf0fc20c0400e8447099e269406885fb1335003e0098fe9005a003c2ae90810cce0efc18e84d7002208cc0fc8239030e0b64029400f80263fa42ae802d001e01ec1d785430d0e06cc01e80290bf600cc16640299fd207fc01683af04ba435c14e400f80260ebc0ff83b7005a400c7f485630aba420400f8037001e00bc015814300520efc01a844709ae15dc1c6822b1412075c14c80ef0761003e00981ff005a410401b90031fd21574333800f075e0edc11981f903663eec0188203056e17ec13087d10a8e111c0e183f88063034484081ef039600c41ec838d045609dc1d84033834e151a017d0030056015a009cc1d08ee1a1c01680631fbe15bc2ac80130c0208040ba805f00ea275c17d8f028027307423b8063005a004c8018421001202b4343856f0aba4204180831d088e08ac1ac883f02fa2132009c687183a15bc2ae801303860efa009c02f06c617ec60e803700f61a1c2b7855d08ee001c0168301088e135c051801308be01542f4402f805a41040038687042e00bc2fd85ff105e00cc22380d10ade) (q (ReplayFast.packedGroup 6 0x1f8448e829b099e03ac12f800703fe006c04487e10746124c10d400f8012003c00c8010801f097c0ff801b01121f8415284410045003601b8233045e00140ff8c4900b2003c03482d9024e179a004c25f000e20dc028801f001a00c400b801d025e008402c818300121acc21884528043107402c800984be001c0ff8fdf0012113a00ec25f000e01440068017003e00c40ff80051fbe0e6c1d1802100f600744ba821a803b06040f7801c8043007c12f839b000e01440068017003607fc41b856f000a3124018805900d2084409388e5011e371a006c25f003e006c003883700a200140ff8c49009200dc02981b31d5e00841cd90070a4a08f400684f521ea1cd428f842f007201ec255402183fe0244097800300b1007e12f800700a2022200ec1b3057a04ec21783d68033097c0ff839b0fc2006a00bc1ff0f523fa4012400f80da0162006c5610a99002e14c891c800300bc16080008013229c21f40018002004c7788074800308647ef8001005e00241c582e90ab643bc0074009801a002c004824904323f7c000802f11f2004c00b808501d9005e12790f51e05003e28482db0b7100261b18009005e005a004c02f004e172c03f82b100120fd43da806e8017010c46e80190432002c017804f0cfe15c41db83f509862374000800d0612012c29586831fa601943b384830e4a0d6c4a6836301da109c613400b91ba00bc007804f003a007c1528abd001a018c025852b0015007e4be801d803a00144ab401d91ba00ec143801d005e013c33d8e5100ba0b045d9401d801e1a2c09a88dd00330864004400180fe00bc0da8019003a007c17980210492019402b802702ee00f40168019004206d400e802f0492009c00f806505e6015c302830700b600ec000855700c20102010c1b5003a00641798020805b0b0418d4021803e010c01782c10786013c03289470076166433d8177008e067c4a1816f0636017200ec00500320074124889500320074124802f12aa006400e82dd005e0194160803300ba170c010802d0f3500ce1248033128616641588e75005a094c37a828080670ac42e2802d0f3643ca016c6b50492026c42c4021856243ca00ec1b5003a25a417a8020803b00bc013801900760074074867b0b320064158800d0a560134094401d805a0112000c67b0b86000406b4019803206d4443801f05e600bc47b88f90b320aac42382c105ba0074617800e803b23e44748303005e23dc08485cb11ba1f3c3e6838f11da0c6c2ab83bd007e23c200cc071029200bc47b82dd0032003c33f8363108e0aac4a880e902a223e400e846f1cd200cc03a4019805e23dc00c800511f219ec2cc8149108e01ac15580e9203a11044784019829200bc47b81b500aa166c078801905ea23a4096806700aa017c20d85cb0ea21b1c0a74019805e0062038c02f058101be048800c807700ec1248858805300a4028402d805a01f201cc02d0071003e016800e80d700b40a94065805a029a02fc02d03a10176016807280ab00b402a405b805a064202cc02d0101015e0168816808b00b44024043805a203a020c02d103500f60168814807700b44004027805a2092010c02d104d004e016908d0055001610c8571062e0014182831c800b008401381ff000a1a0c009838b0c16157441b8070804f009c01d8e8102da0b0201dc02700d60014160402786c600b400f900300ea1a0c0198635004e00ea019ce81189205b403c402780d63bca002c007000a15d469f40258f52015c25d81a907160172005c00b1855005600d802d0066005402f83cf001a23ac40c886713460094023808d016a1a9435086d90dca00f40208be517ae0dfc0138bdb12923a9c6a8836b113d0106150801b11d600340df823703da25242938972807b00b440c800d003623ac433804700be0b3c5e940158082010c150801b04fe003401688eb103226ac01e8867029a086400a804708ee26bc4a4867d01163eca021c867007a00b440c80251356006c475800d008e007c4d7867d1f6600b440c801b11d6011c0374041807a006c01688eb103226ac48c8867008e007c4d7867d00ed00f60168819003623ac0068867008e02c443388a1005a206400d88eb0d4a1ac404d896a803700b440c801b004b067c433401b808a009402085b7134a07fc01e8305134629dc4b589af005a20640068489003626a402188a106d201640414043892e356a00dc03d0d16016c4a481ff060a00b400d88188083009401e868b00b6252418381ff060a268c2ab896b008a26b44d7825f076e00b440c87e70fca1104433803f134d00f6012803d008a07fc2b88c4908a219644d5802d1032068c53b89ad076e0a2c4d3896b135e19ec00680410086338c1b486911292022c2324043848a26b2020c46f02e20dca01ec045004a29dc4b589af135a00b440c865903fe26546898605007a26ac11d81a3134a15c462483b70c4e0a2c45089a7214a0dcc20c8f52807b0094345805b129207fc18289a30aae01142b88867076e268c4d78995060625ac4d6802d10321f9c3f2803f134e26bc53b800d088226942db8489063a356a012c045005a206402089490d0607fc006804313560a7c01e8024808700b440c8867033e01040ff8305005a20644a4801b135218ac824804280b31a8c078912e808b07fc0144031846600da015c02d00be) (ReplayFast.packedGroup 3 0x60d8c00285a30001001600080030ae2001c1604001805e01d400182890006001400081b5006a3f7c6248003000a000426c8088800b15c41db8003002a0aac4c34003800a002c015800304be001c00481ff003611440148986800b00c400d8013006e08bc12f8009000e00140ff8c4900b20034034805105b20374257812707a5002e00d8037045e00c40ff8c490016016403482d9000a049c00481fb0062097c00381ff123a0144228400b801e07fc6248031006e08bc7dd825f000e002400285b703f6034c01485eb0016006a007c25f0012001c228400981a6004c002825f03fe002400780310036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24180 : (runProg 6 (evenMask 217) (s24180,get4 s24180 0) p24180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h98 h100 h102 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,Z5853,Z1016,Z1016⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨Z3119,(R (R Z7766 u98 98) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),(R Z5047 u76 76),(R (R u70 (R Z295 u66 66) 70) u102 102),(R (R u70 (R Z295 u66 66) 70) u102 102)⟩,⟨(R Z1310 u18 18),Z6244,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2360,(R Z7129 u98 98),Z2360,Z2360⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z5276 u100 100),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6472,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7488 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u79 Z743 79),(R Z5583 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1932 38),Z6671,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),Z7634,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩,⟨⟨⟨Z88,(R (R Z4854 u32 32) u96 96),Z88,Z88⟩,⟨(R Z1075 u81 81),(R Z5975 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2166 108),Z6860,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3195,Z7814,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R Z6287 u118 118),Z1394,Z1394⟩,⟨Z2387,(R Z7168 u118 118),Z2387,Z2387⟩,Z3392⟩,⟨⟨(R Z587 u44 44),(R (R Z5368 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1765,(R Z6539 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R (R Z7512 u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3651⟩,⟨⟨(R u15 Z765 15),(R (R Z5662 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2009,(R Z6738 u98 98),Z2009,Z2009⟩,⟨Z2989,Z7656,Z2989,Z2989⟩,Z3874⟩⟩,⟨⟨⟨Z150,(R (R (R Z4910 u32 32) u76 76) u96 96),Z150,Z150⟩,⟨(R Z1179 u88 88),Z6026,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2269 108),Z7081,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u70 Z394 70),Z5189,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6358 u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7329,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3454⟩,⟨⟨(R u79 Z658 79),Z5431,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),Z6571,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z7531 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨Z938,(R (R Z5737 u32 32) u96 96),Z938,Z938⟩,⟨Z2037,(R Z6777 u118 118),Z2037,Z2037⟩,⟨(R u63 Z3019 63),(R Z7685 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4978 u76 76) u90 90),Z194,Z194⟩,⟨(R (R Z1282 u81 81) u90 90),Z6136,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2338,Z7110,Z2338,Z2338⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5225 u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,Z6404,Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z7408 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3524⟩,⟨⟨(R u70 Z711 70),Z5499,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u38 Z1874 38),Z6618,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),(R (R Z7566 u88 88) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨Z978,(R Z5775 u100 100),Z978,Z978⟩,⟨Z2105,(R Z6802 u88 88),Z2105,Z2105⟩,⟨(R Z3092 u44 44),(R Z7728 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4471 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z5868,Z1046,Z1046⟩,⟨Z2144,Z6838,Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z7772,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,(R Z5063 u100 100),Z300,Z300⟩,⟨Z1355,Z6252,Z1355,Z1355⟩,⟨(R u38 Z2365 38),(R (R Z7135 u98 98) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3296 127)⟩,⟨⟨Z512,Z5312,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6490,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7498 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3613⟩,⟨⟨(R u79 Z748 79),(R (R Z5601 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1941 38),Z6698,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2952 113),Z7640,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4860 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1085,(R Z5991 u98 98),Z1085,Z1085⟩,⟨(R u108 Z2175 108),Z6880,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3199,Z7841,Z3199,Z3199⟩⟩,⟨⟨Z370,(R (R Z5143 u32 32) u96 96),Z370,Z370⟩,⟨Z1402,Z6306,Z1402,Z1402⟩,⟨(R Z2396 u102 102),(R Z7293 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3418⟩,⟨⟨(R Z591 u44 44),(R Z5374 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1773,(R Z6547 u98 98),Z1773,Z1773⟩,⟨Z2656,(R Z7518 u88 88),Z2656,Z2656⟩,Z3665⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z6744,Z2016,Z2016⟩,⟨Z2997,Z7663,Z2997,Z2997⟩,Z3879⟩⟩,⟨⟨⟨Z159,(R (R Z4927 u76 76) u100 100),Z159,Z159⟩,⟨Z1188,Z6107,Z1188,Z1188⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7089 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u1 Z411 1),Z5196,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1478,(R Z6367 u88 88),Z1478,Z1478⟩,⟨(R Z2477 u44 44),Z7350,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3460⟩,⟨⟨Z671,(R (R (R Z5454 u32 32) u96 96) u100 100),Z671,Z671⟩,⟨Z1822,Z6580,Z1822,Z1822⟩,⟨(R u113 Z2744 113),(R Z7539 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3706⟩,⟨⟨Z949,(R (R Z5742 u32 32) u96 96),Z949,Z949⟩,⟨(R u38 Z2045 38),Z6782,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3037 63),(R Z7690 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4189⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1287 u81 81),Z6147,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2344,Z7115,Z2344,Z2344⟩,(R u127 Z3255 127)⟩,⟨⟨Z471,(R (R Z5247 u32 32) u96 96),Z471,Z471⟩,⟨Z1518,Z6435,Z1518,Z1518⟩,⟨(R u113 Z2530 113),Z7427,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3547⟩,⟨⟨Z716,(R Z5531 u90 90),Z716,Z716⟩,⟨Z1912,Z6627,Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R Z7590 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩,⟨⟨Z989,(R Z5785 u100 100),Z989,Z989⟩,⟨Z2110,Z6815,Z2110,Z2110⟩,⟨(R Z3097 u44 44),(R Z7737 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R (R Z4516 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4807,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,Z5931,Z1057,Z1057⟩,⟨Z2154,(R Z6845 u98 98),Z2154,Z2154⟩,⟨(R u127 Z3162 127),Z7793,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5077 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,Z6263,Z1370,Z1370⟩,⟨Z2371,Z7148,Z2371,Z2371⟩,Z3321⟩,⟨⟨(R u79 Z550 79),(R Z5333 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6495 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z7502 u88 88) u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),(R (R Z5607 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z6706,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z7644 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1110 70),Z6000,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2212 u44 44),(R Z7054 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3203⟩,⟨⟨(R Z376 u6 6),(R Z5151 u100 100),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1409,Z6319,Z1409,Z1409⟩,⟨Z2401,(R Z7308 u88 88),Z2401,Z2401⟩,Z3434⟩,⟨⟨(R u15 Z634 15),Z5393,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1789,(R Z6558 u98 98),Z1789,Z1789⟩,⟨(R u120 Z2678 120),(R (R Z7522 u88 88) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5725 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,(R Z6765 u88 88),Z2027,Z2027⟩,⟨Z3008,Z7670,Z3008,Z3008⟩,Z3883⟩⟩,⟨⟨⟨Z164,(R Z4936 u76 76),Z164,Z164⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6114 u88 88),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7094 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z434 65),Z5202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z6387 u88 88),Z1491,Z1491⟩,⟨(R u108 Z2492 108),(R Z7359 u98 98),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3500⟩,⟨⟨Z694,(R (R Z5459 u32 32) u96 96),Z694,Z694⟩,⟨Z1830,Z6599,Z1830,Z1830⟩,⟨(R u38 Z2773 38),(R (R Z7550 u88 88) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3715⟩,⟨⟨(R Z964 u81 81),(R (R Z5748 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2065,(R Z6793 u88 88),Z2065,Z2065⟩,⟨(R u127 Z3051 127),Z7698,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,(R Z6162 u118 118),Z1294,Z1294⟩,⟨(R u38 Z2350 38),Z7119,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3259 127)⟩,⟨⟨Z478,(R (R Z5262 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1526 u32 32),(R Z6454 u98 98),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2535 113),Z7437,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3564⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),Z6643,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),Z7609,(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩,Z3765⟩,⟨⟨(R u82 Z999 82),Z5824,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2121,Z6820,Z2121,Z2121⟩,⟨Z3106,(R Z7744 u98 98),Z3106,Z3106⟩,(R (R Z4536 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R Z4849 u32 32) u96 96) u100 100),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1070 u81 81),Z5960,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2159 u44 44),(R Z6854 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3166 127),Z7800,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5105 u90 90) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,Z6278,Z1389,Z1389⟩,⟨Z2380,Z7157,Z2380,Z2380⟩,Z3328⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6527 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z7508 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨(R u15 Z759 15),(R (R Z5656 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,Z6732,Z2002,Z2002⟩,⟨Z2978,(R Z7649 u98 98),Z2978,Z2978⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4892,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,Z6019,Z1155,Z1155⟩,⟨(R u108 Z2219 108),Z7065,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3215⟩,⟨⟨(R u70 Z380 70),Z5174,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6342 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7314 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3445⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,(R (R Z6564 u98 98) u118 118),Z1810,Z1810⟩,⟨(R u120 Z2691 120),(R (R Z7527 u88 88) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3686⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5730 u32 32) u96 96),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u38 Z2031 38),Z6771,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3015 u90 90),Z7677,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z4955 u32 32) u76 76) u96 96),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1273,Z6126,Z1273,Z1273⟩,⟨Z2328,Z7106,Z2328,Z2328⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z446 65),Z5207,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R Z6398 u88 88),Z1497,Z1497⟩,⟨Z2504,Z7392,Z2504,Z2504⟩,Z3510⟩,⟨⟨(R u70 Z702 70),(R Z5469 u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1843 u44 44),Z6607,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z7562 u88 88) u118 118),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3733⟩,⟨⟨(R Z969 u81 81),(R Z5764 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,(R Z6797 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z7709,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4328 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z5015 u76 76) u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1301,Z6234,Z1301,Z1301⟩,⟨(R u38 Z2356 38),Z7125,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3264⟩,⟨⟨Z484,(R (R Z5267 u32 32) u96 96),Z484,Z484⟩,⟨Z1546,Z6460,Z1546,Z1546⟩,⟨(R u49 Z2542 49),(R (R Z7451 u98 98) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1926 38),Z6659,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2912,Z7629,Z2912,Z2912⟩,Z3794⟩,⟨⟨Z1006,Z5833,Z1006,Z1006⟩,⟨Z2131,Z6828,Z2131,Z2131⟩,⟨(R u108 Z3111 108),(R Z7756 u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4560 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1021 u88 88),Z5859,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,Z6835,Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z7767 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),Z5057,(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨(R Z1314 u18 18),Z6246,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2362 38),(R Z7131 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z5296,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6483,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7489 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),(R (R Z5587 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1935 38),Z6691,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2943 113),Z7635,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4855 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,Z5984,Z1076,Z1076⟩,⟨Z2168,(R Z6867 u118 118),Z2168,Z2168⟩,⟨Z3196,Z7816,Z3196,Z3196⟩⟩,⟨⟨Z349,(R (R Z5140 u32 32) u96 96),Z349,Z349⟩,⟨Z1396,Z6290,Z1396,Z1396⟩,⟨Z2390,Z7169,Z2390,Z2390⟩,Z3393⟩,⟨⟨(R Z588 u44 44),(R (R Z5369 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1770,(R Z6540 u98 98),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z7513 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3652⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,Z6739,Z2010,Z2010⟩,⟨Z2990,Z7657,Z2990,Z2990⟩,Z3875⟩⟩,⟨⟨⟨Z152,(R Z4921 u76 76),Z152,Z152⟩,⟨(R Z1180 u88 88),Z6027,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2271 108),(R Z7083 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3226⟩,⟨⟨(R Z404 u88 88),Z5193,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1447,(R (R Z6362 u88 88) u98 98),Z1447,Z1447⟩,⟨Z2454,Z7331,Z2454,Z2454⟩,Z3455⟩,⟨⟨(R u79 Z659 79),(R (R Z5432 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z6575,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z7532 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨Z940,(R (R Z5738 u32 32) u96 96),Z940,Z940⟩,⟨Z2039,Z6778,Z2039,Z2039⟩,⟨(R u63 Z3024 63),(R Z7687 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6139,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2339,Z7111,Z2339,Z2339⟩,(R u127 Z3252 127)⟩,⟨⟨Z455,(R Z5228 u90 90),Z455,Z455⟩,⟨Z1507,(R Z6410 u98 98),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z7415,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3525⟩,⟨⟨(R u70 Z712 70),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u38 Z1879 38),Z6619,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),Z7567,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨Z980,(R Z5777 u100 100),Z980,Z980⟩,⟨Z2107,(R Z6803 u88 88),Z2107,Z2107⟩,⟨(R Z3094 u44 44),(R Z7730 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4472 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4773 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,Z5871,Z1048,Z1048⟩,⟨Z2145,(R Z6841 u98 98),Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z7773,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5066,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z6254 u98 98),Z1364,Z1364⟩,⟨(R u38 Z2366 38),(R Z7136 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5316 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6491,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R (R Z7499 u88 88) u118 118),Z2594,Z2594⟩,Z3620⟩,⟨⟨(R u79 Z749 79),(R (R Z5602 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 (R Z1946 u6 6) 38),Z6699,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R u113 Z2953 113),(R Z7641 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4864 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R Z5992 u98 98),Z1091,Z1091⟩,⟨(R u108 Z2178 108),(R Z6881 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3200,(R Z7849 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z372,(R (R Z5144 u32 32) u96 96),Z372,Z372⟩,⟨Z1403,(R Z6310 u98 98),Z1403,Z1403⟩,⟨(R Z2398 u102 102),Z7296,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3420⟩,⟨⟨Z618,(R Z5378 u100 100),Z618,Z618⟩,⟨Z1786,(R Z6555 u98 98),Z1786,Z1786⟩,⟨Z2667,(R Z7519 u88 88),Z2667,Z2667⟩,Z3671⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5713 u32 32) u96 96) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2019,Z6745,Z2019,Z2019⟩,⟨Z3002,Z7664,Z3002,Z3002⟩,Z3880⟩⟩,⟨⟨⟨Z160,(R Z4929 u76 76),Z160,Z160⟩,⟨Z1194,Z6108,Z1194,Z1194⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7091 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5197 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,(R Z6375 u88 88),Z1479,Z1479⟩,⟨Z2478,(R Z7351 u118 118),Z2478,Z2478⟩,Z3465⟩,⟨⟨Z690,(R (R Z5456 u32 32) u96 96),Z690,Z690⟩,⟨Z1824,Z6587,Z1824,Z1824⟩,⟨(R u113 Z2745 113),(R Z7542 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3708⟩,⟨⟨Z951,(R (R Z5743 u32 32) u96 96),Z951,Z951⟩,⟨Z2048,Z6785,Z2048,Z2048⟩,⟨(R u127 Z3045 127),(R Z7693 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4191⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1289,Z6148,Z1289,Z1289⟩,⟨Z2345,(R Z7116 u118 118),Z2345,Z2345⟩,(R u127 Z3256 127)⟩,⟨⟨Z472,(R (R (R Z5258 u32 32) u96 96) u100 100),Z472,Z472⟩,⟨Z1519,Z6446,Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z7432 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3553⟩,⟨⟨(R u70 Z717 70),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1917,Z6631,Z1917,Z1917⟩,⟨(R u120 Z2891 120),(R Z7594 u98 98),(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3762⟩,⟨⟨Z990,Z5817,Z990,Z990⟩,⟨Z2112,Z6817,Z2112,Z2112⟩,⟨Z3099,(R (R Z7739 u98 98) u118 118),Z3099,Z3099⟩,(R (R Z4524 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,Z5943,Z1058,Z1058⟩,⟨Z2155,(R (R Z6846 u98 98) u118 118),Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z7794 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),Z5081,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,Z6267,Z1371,Z1371⟩,⟨Z2375,Z7149,Z2375,Z2375⟩,Z3323⟩,⟨⟨(R u79 Z551 79),(R (R Z5341 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6499,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7503 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩,⟨⟨(R u79 Z754 79),Z5628,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,Z6707,Z1989,Z1989⟩,⟨Z2961,(R Z7645 u98 98),Z2961,Z2961⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4888,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 (R u70 Z1119 70) 82),Z6003,(R u82 (R u70 Z1119 70) 82),(R u82 (R u70 Z1119 70) 82)⟩,⟨(R Z2214 u44 44),Z7057,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3209⟩,⟨⟨(R Z377 u6 6),(R Z5153 u100 100),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1410,Z6323,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7309 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3436⟩,⟨⟨Z643,Z5404,Z643,Z643⟩,⟨Z1791,(R Z6559 u98 98),Z1791,Z1791⟩,⟨(R u120 Z2680 120),(R (R Z7523 u88 88) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3682⟩,⟨⟨(R u82 Z903 82),(R (R Z5726 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2028,Z6767,Z2028,Z2028⟩,⟨Z3012,(R Z7671 u118 118),Z3012,Z3012⟩,Z3980⟩⟩,⟨⟨⟨Z165,(R (R (R Z4941 u32 32) u76 76) u96 96),Z165,Z165⟩,⟨Z1235,(R Z6115 u88 88),Z1235,Z1235⟩,⟨Z2318,Z7095,Z2318,Z2318⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z437 65),Z5203,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R Z6391 u88 88),Z1494,Z1494⟩,⟨(R u108 Z2493 108),(R Z7361 u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3501⟩,⟨⟨(R Z695 u6 6),(R (R Z5460 u32 32) u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1831,Z6600,Z1831,Z1831⟩,⟨(R Z2775 u56 56),(R Z7554 u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3716⟩,⟨⟨(R Z965 u81 81),(R (R Z5749 u32 32) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u120 Z2066 120),(R Z6794 u88 88),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u127 Z3056 127),Z7702,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4269 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,(R Z6163 u118 118),Z1295,Z1295⟩,⟨Z2351,Z7120,Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨Z481,(R (R Z5263 u32 32) u96 96),Z481,Z481⟩,⟨Z1534,(R Z6455 u98 98),Z1534,Z1534⟩,⟨(R u113 Z2537 113),Z7441,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3566⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),(R Z6647 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),Z7611,(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩,Z3767⟩,⟨⟨(R u82 Z1000 82),Z5826,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2122,Z6822,Z2122,Z2122⟩,⟨(R u108 Z3107 108),(R Z7745 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4540 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4851 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u81 81),Z5966,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2162 u44 44),Z6855,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3175,Z7804,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),(R Z5111 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,Z6282,Z1390,Z1390⟩,⟨Z2381,Z7159,Z2381,Z2381⟩,Z3352⟩,⟨⟨(R Z562 u76 76),(R (R Z5365 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z7509 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩,⟨⟨(R u15 Z760 15),(R (R Z5658 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,(R Z6734 u88 88),Z2004,Z2004⟩,⟨Z2981,(R (R Z7650 u98 98) u118 118),Z2981,Z2981⟩,Z3863⟩⟩,⟨⟨⟨Z139,Z4893,Z139,Z139⟩,⟨Z1167,(R Z6022 u118 118),Z1167,Z1167⟩,⟨(R u108 Z2223 108),Z7067,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3219⟩,⟨⟨(R u70 Z383 70),Z5177,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6343 u118 118),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7317 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3446⟩,⟨⟨(R u79 Z648 79),(R (R Z5421 u90 90) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R Z6566 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2697 u100 100),(R (R Z7528 u88 88) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3688⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R Z5731 u32 32) u96 96),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 Z2032 38),Z6773,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3016 u90 90),Z7682,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4956 u76 76) u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1274,(R Z6131 u98 98),Z1274,Z1274⟩,⟨Z2329,Z7107,Z2329,Z2329⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z447 65),Z5210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z6399 u88 88),Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z7395 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3517⟩,⟨⟨(R u70 Z705 70),(R Z5471 u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1844 u44 44),Z6615,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7563 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3735⟩,⟨⟨Z970,(R Z5768 u100 100),Z970,Z970⟩,⟨Z2084,(R Z6798 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R Z7710 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4380 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u70 Z281 70),(R Z5030 u76 76),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1304,Z6235,Z1304,Z1304⟩,⟨(R u38 Z2357 38),(R Z7126 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3265 63)⟩,⟨⟨Z485,(R Z5270 u100 100),Z485,Z485⟩,⟨(R (R Z1547 u90 90) u96 96),Z6462,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R Z7466 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3578⟩,⟨⟨(R u15 Z737 15),(R (R Z5550 u90 90) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1927 38),Z6663,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),Z7631,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩,⟨⟨(R u82 Z1010 82),Z5834,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2133,(R Z6829 u98 98),Z2133,Z2133⟩,⟨(R u108 Z3113 108),(R Z7758 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4572 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4753,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5864,Z1023,Z1023⟩,⟨Z2142,Z6836,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R (R Z7768 u98 98) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u102 102),(R Z5059 u90 90),(R (R u70 (R Z298 u66 66) 70) u102 102),(R (R u70 (R Z298 u66 66) 70) u102 102)⟩,⟨Z1341,Z6250,Z1341,Z1341⟩,⟨(R u38 Z2363 38),(R Z7133 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z5297,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6486 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R Z7490 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3598⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1936 38),(R Z6695 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),Z7636,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4857 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1078,Z5986,Z1078,Z1078⟩,⟨Z2169,Z6870,Z2169,Z2169⟩,⟨Z3197,Z7819,Z3197,Z3197⟩⟩,⟨⟨Z353,(R (R Z5141 u32 32) u96 96),Z353,Z353⟩,⟨Z1397,Z6292,Z1397,Z1397⟩,⟨Z2393,Z7171,Z2393,Z2393⟩,Z3394⟩,⟨⟨(R Z589 u44 44),(R (R Z5371 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1771,(R Z6543 u98 98),Z1771,Z1771⟩,⟨(R u113 Z2636 113),(R Z7514 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3654⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2013,Z6741,Z2013,Z2013⟩,⟨Z2992,Z7659,Z2992,Z2992⟩,Z3876⟩⟩,⟨⟨⟨Z156,(R (R Z4923 u76 76) u90 90),Z156,Z156⟩,⟨Z1183,Z6028,Z1183,Z1183⟩,⟨(R u108 Z2274 108),(R Z7084 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3227 u118 118)⟩,⟨⟨Z406,(R Z5194 u90 90),Z406,Z406⟩,⟨Z1452,(R (R Z6363 u88 88) u98 98),Z1452,Z1452⟩,⟨(R Z2475 u44 44),Z7336,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3456⟩,⟨⟨(R u79 Z660 79),(R Z5433 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1819,Z6576,Z1819,Z1819⟩,⟨(R u113 Z2739 113),(R Z7536 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨Z941,(R (R Z5739 u32 32) u96 96),Z941,Z941⟩,⟨(R u38 Z2041 38),(R Z6779 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3025 63),(R Z7688 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6143,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2342,Z7112,Z2342,Z2342⟩,(R u127 Z3253 127)⟩,⟨⟨Z459,(R Z5234 u90 90),Z459,Z459⟩,⟨Z1509,(R Z6411 u98 98),Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z7422,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R u70 Z714 70),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1897,(R Z6623 u118 118),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z7577,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨Z987,(R Z5778 u100 100),Z987,Z987⟩,⟨Z2108,(R (R Z6804 u88 88) u118 118),Z2108,Z2108⟩,⟨(R Z3095 u44 44),(R Z7732 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R (R Z4513 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4788 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,Z5875,Z1051,Z1051⟩,⟨Z2146,(R Z6842 u98 98),Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7780 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),Z5069,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z6255 u98 98),Z1366,Z1366⟩,⟨Z2367,Z7142,Z2367,Z2367⟩,Z3318⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6492,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7500 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨(R u79 Z750 79),(R (R Z5604 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z6702 u118 118),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u113 Z2955 113),Z7642,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1107 82),Z5995,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2181,Z6882,Z2181,Z2181⟩,⟨Z3201,Z7850,Z3201,Z3201⟩⟩,⟨⟨Z373,(R (R Z5146 u32 32) u96 96),Z373,Z373⟩,⟨Z1404,(R Z6311 u98 98),Z1404,Z1404⟩,⟨(R Z2399 u102 102),Z7304,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3432⟩,⟨⟨(R u15 Z621 15),(R Z5380 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1787,(R Z6556 u98 98),Z1787,Z1787⟩,⟨(R Z2670 u56 56),(R (R Z7520 u88 88) u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,Z6747,Z2024,Z2024⟩,⟨Z3003,(R Z7665 u118 118),Z3003,Z3003⟩,Z3881⟩⟩,⟨⟨⟨Z161,(R Z4930 u76 76),Z161,Z161⟩,⟨(R (R Z1204 u32 32) u56 56),Z6110,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7092 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z415 1),(R Z5198 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R Z6379 u88 88),Z1482,Z1482⟩,⟨(R Z2479 u44 44),(R Z7355 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3467⟩,⟨⟨(R Z692 u6 6),(R (R Z5457 u32 32) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1825,Z6591,Z1825,Z1825⟩,⟨(R Z2750 u118 118),(R (R Z7544 u88 88) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3710⟩,⟨⟨Z952,(R (R Z5745 u32 32) u96 96),Z952,Z952⟩,⟨(R Z2055 u56 56),Z6790,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3049 127),(R Z7694 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1291,Z6155,Z1291,Z1291⟩,⟨Z2347,Z7117,Z2347,Z2347⟩,(R u127 Z3257 127)⟩,⟨⟨Z473,(R (R Z5260 u32 32) u96 96),Z473,Z473⟩,⟨Z1520,Z6450,Z1520,Z1520⟩,⟨(R u113 Z2532 113),(R Z7434 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3557⟩,⟨⟨Z720,(R (R (R Z5534 u32 32) u90 90) u96 96),Z720,Z720⟩,⟨(R Z1918 u102 102),Z6632,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 Z2902 120),(R Z7596 u98 98),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3763⟩,⟨⟨Z995,Z5819,Z995,Z995⟩,⟨Z2113,Z6818,Z2113,Z2113⟩,⟨(R u108 Z3100 108),(R Z7740 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R (R Z4528 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4827 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1059,(R Z5947 u118 118),Z1059,Z1059⟩,⟨Z2156,(R Z6847 u98 98),Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z7795,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5091 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,Z6268,Z1381,Z1381⟩,⟨Z2377,(R Z7150 u118 118),Z2377,Z2377⟩,Z3324⟩,⟨⟨(R u79 Z555 79),(R Z5342 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6507,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z7504 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1999,(R Z6710 u118 118),Z1999,Z1999⟩,⟨Z2965,(R Z7646 u98 98),Z2965,Z2965⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4889,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,Z6007,Z1130,Z1130⟩,⟨(R u108 Z2217 108),(R Z7058 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3210⟩,⟨⟨Z378,Z5166,Z378,Z378⟩,⟨Z1414,Z6327,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7310 u88 88) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3437⟩,⟨⟨(R u79 Z645 79),Z5408,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R (R Z6562 u98 98) u118 118),Z1808,Z1808⟩,⟨(R u120 Z2684 120),(R (R Z7524 u88 88) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3683⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R Z5727 u32 32) u96 96),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨Z2029,Z6768,Z2029,Z2029⟩,⟨(R Z3013 u90 90),Z7672,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R Z4942 u76 76) u100 100),Z173,Z173⟩,⟨Z1236,Z6122,Z1236,Z1236⟩,⟨Z2319,Z7096,Z2319,Z2319⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z440 65),Z5204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R (R Z6394 u88 88) u118 118),Z1495,Z1495⟩,⟨(R u108 Z2497 108),Z7380,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3505⟩,⟨⟨(R Z696 u6 6),(R (R Z5462 u32 32) u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1834,Z6603,Z1834,Z1834⟩,⟨Z2806,(R Z7556 u88 88),Z2806,Z2806⟩,Z3719⟩,⟨⟨(R Z966 u81 81),(R (R Z5752 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u120 Z2076 120),(R Z6795 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z3057 127),(R Z7703 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4271 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z6166,Z1298,Z1298⟩,⟨Z2352,Z7121,Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨Z482,(R (R Z5264 u32 32) u96 96),Z482,Z482⟩,⟨Z1535,(R Z6456 u98 98),Z1535,Z1535⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7443,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3569⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z6651,Z1923,Z1923⟩,⟨(R u120 (R Z2910 u88 88) 120),Z7617,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩,Z3773⟩,⟨⟨Z1004,Z5827,Z1004,Z1004⟩,⟨Z2125,Z6825,Z2125,Z2125⟩,⟨Z3108,(R Z7751 u98 98),Z3108,Z3108⟩,(R (R Z4548 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4852 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u81 81),Z5967,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2163 108),Z6856,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3177,Z7805,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5116 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,Z6283,Z1392,Z1392⟩,⟨Z2384,Z7162,Z2384,Z2384⟩,Z3357⟩,⟨⟨Z567,(R (R Z5366 u32 32) u96 96),Z567,Z567⟩,⟨(R u38 Z1723 38),(R Z6535 u98 98),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2632 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩,⟨⟨(R u15 Z762 15),(R (R Z5659 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2006,Z6736,Z2006,Z2006⟩,⟨Z2984,(R Z7651 u98 98),Z2984,Z2984⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4894,Z141,Z141⟩,⟨(R Z1176 u88 88),(R Z6023 u118 118),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2224 108),Z7071,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3222⟩,⟨⟨(R u70 Z390 70),Z5186,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6346,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7318 u88 88) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3451⟩,⟨⟨(R u79 Z656 79),(R Z5424 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R Z6567 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3690⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R Z5734 u32 32) u96 96),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 Z2034 38),Z6775,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3017 u90 90),(R Z7683 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1277,(R Z6132 u98 98),Z1277,Z1277⟩,⟨Z2330,(R Z7108 u98 98),Z2330,Z2330⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5211 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R Z6400 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z7396,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3519⟩,⟨⟨(R u70 Z706 70),Z5484,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1871,Z6616,Z1871,Z1871⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z7564 u88 88) u118 118),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3742⟩,⟨⟨Z976,(R Z5770 u100 100),Z976,Z976⟩,⟨Z2086,(R Z6799 u88 88),Z2086,Z2086⟩,⟨Z3071,(R Z7716 u118 118),Z3071,Z3071⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z5032 u76 76),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1307,Z6242,Z1307,Z1307⟩,⟨Z2358,Z7127,Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨Z492,(R Z5271 u100 100),Z492,Z492⟩,⟨(R (R Z1548 u90 90) u96 96),Z6464,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z7472 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3579⟩,⟨⟨(R u15 Z741 15),(R Z5562 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1929 38),(R Z6667 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2921 49),(R Z7632 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩,⟨⟨(R u82 Z1011 82),Z5843,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2134,Z6830,Z2134,Z2134⟩,⟨(R u108 Z3114 108),(R Z7763 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4757 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,Z5865,Z1025,Z1025⟩,⟨Z2143,(R Z6837 u118 118),Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z7769,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u70 (R Z299 u66 66) 70) u102 102),(R (R Z5062 u32 32) u96 96),(R (R u70 (R Z299 u66 66) 70) u102 102),(R (R u70 (R Z299 u66 66) 70) u102 102)⟩,⟨Z1343,Z6251,Z1343,Z1343⟩,⟨Z2364,(R Z7134 u98 98),Z2364,Z2364⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),Z5303,(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7497 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3604⟩,⟨⟨(R u79 Z747 79),(R (R Z5600 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1938 38),(R Z6696 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2947 113),Z7639,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4858 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1080,(R Z5990 u98 98),Z1080,Z1080⟩,⟨(R u108 Z2174 108),Z6878,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3198,Z7839,Z3198,Z3198⟩⟩,⟨⟨Z359,(R (R Z5142 u32 32) u96 96),Z359,Z359⟩,⟨Z1398,Z6302,Z1398,Z1398⟩,⟨(R Z2395 u102 102),(R Z7172 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3395⟩,⟨⟨(R Z590 u44 44),(R (R Z5372 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1772,(R Z6544 u98 98),Z1772,Z1772⟩,⟨Z2647,(R Z7515 u88 88),Z2647,Z2647⟩,Z3661⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z6742,Z2015,Z2015⟩,⟨Z2994,Z7660,Z2994,Z2994⟩,Z3878⟩⟩,⟨⟨⟨Z158,(R (R (R Z4926 u32 32) u76 76) u96 96),Z158,Z158⟩,⟨Z1185,Z6106,Z1185,Z1185⟩,⟨(R u108 Z2280 108),(R (R Z7085 u88 88) u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u1 Z408 1),Z5195,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,(R (R Z6364 u88 88) u98 98),Z1470,Z1470⟩,⟨(R Z2476 u44 44),Z7340,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3458⟩,⟨⟨Z669,(R (R Z5443 u32 32) u96 96),Z669,Z669⟩,⟨Z1821,Z6579,Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩,⟨⟨Z948,(R (R Z5741 u32 32) u96 96),Z948,Z948⟩,⟨(R u38 Z2043 38),Z6781,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3031 63),(R Z7689 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6144,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2343,Z7114,Z2343,Z2343⟩,(R u127 Z3254 127)⟩,⟨⟨Z463,(R (R Z5236 u32 32) u96 96),Z463,Z463⟩,⟨Z1510,Z6423,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z7423,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3545⟩,⟨⟨(R u70 Z715 70),(R (R Z5522 u90 90) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1911,(R Z6624 u118 118),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z7587,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨Z988,(R Z5779 u100 100),Z988,Z988⟩,⟨Z2109,(R Z6805 u88 88),Z2109,Z2109⟩,⟨(R Z3096 u44 44),(R Z7734 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R (R Z4515 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4802 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1052,(R Z5915 u98 98),Z1052,Z1052⟩,⟨Z2153,(R Z6844 u98 98),Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z7783,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5074 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z6259,Z1369,Z1369⟩,⟨(R u38 Z2368 38),Z7144,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R (R Z5330 u90 90) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6494 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z7501 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩,⟨⟨(R u79 Z751 79),(R (R Z5606 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R Z1950 u6 6) 38),(R Z6703 u118 118),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u113 Z2956 113),(R Z7643 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 (R u70 Z1108 70) 82),Z5999,(R u82 (R u70 Z1108 70) 82),(R u82 (R u70 Z1108 70) 82)⟩,⟨(R Z2187 u98 98),(R Z6883 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3202,(R Z7852 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z5147 u32 32) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1408,Z6315,Z1408,Z1408⟩,⟨(R Z2400 u102 102),(R Z7305 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3433⟩,⟨⟨(R u15 Z622 15),(R Z5381 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,(R Z6557 u98 98),Z1788,Z1788⟩,⟨Z2671,(R Z7521 u88 88),Z2671,Z2671⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,Z6764,Z2025,Z2025⟩,⟨Z3005,Z7669,Z3005,Z3005⟩,Z3882⟩⟩,⟨⟨⟨Z162,(R Z4931 u76 76),Z162,Z162⟩,⟨(R Z1205 u56 56),Z6111,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7093 u88 88) u118 118),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z426 1),Z5200,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z6380 u88 88),Z1490,Z1490⟩,⟨(R u108 Z2491 108),(R Z7356 u98 98),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3498⟩,⟨⟨(R Z693 u6 6),(R (R Z5458 u32 32) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1828,(R Z6595 u118 118),Z1828,Z1828⟩,⟨(R u38 Z2770 38),(R Z7549 u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3713⟩,⟨⟨Z960,(R (R Z5746 u32 32) u96 96),Z960,Z960⟩,⟨(R u120 Z2064 120),(R Z6791 u118 118),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3050 127),(R (R Z7695 u98 98) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z6159,Z1292,Z1292⟩,⟨Z2348,(R Z7118 u98 98),Z2348,Z2348⟩,(R u127 Z3258 127)⟩,⟨⟨Z475,(R (R Z5261 u32 32) u96 96),Z475,Z475⟩,⟨(R Z1522 u32 32),Z6452,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2534 113),Z7436,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3561⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),Z6639,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R (R Z2907 u88 88) u118 118) 120),Z7604,(R u120 (R (R Z2907 u88 88) u118 118) 120),(R u120 (R (R Z2907 u88 88) u118 118) 120)⟩,Z3764⟩,⟨⟨(R u82 Z998 82),Z5823,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2115,(R Z6819 u98 98),Z2115,Z2115⟩,⟨(R u108 Z3105 108),(R Z7741 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R (R Z4532 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4838 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z5959,Z1063,Z1063⟩,⟨(R Z2158 u44 44),Z6849,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3165 127),Z7799,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,Z6271,Z1388,Z1388⟩,⟨Z2378,Z7151,Z2378,Z2378⟩,Z3325⟩,⟨⟨(R u79 Z556 79),(R (R Z5352 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z7505 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩,⟨⟨Z758,(R (R Z5655 u32 32) u96 96),Z758,Z758⟩,⟨Z2001,(R Z6711 u118 118),Z2001,Z2001⟩,⟨Z2977,(R Z7648 u98 98),Z2977,Z2977⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4890,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,Z6015,Z1154,Z1154⟩,⟨(R u108 Z2218 108),Z7062,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3213⟩,⟨⟨(R Z379 u6 6),Z5168,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1429,Z6339,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7313 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3439⟩,⟨⟨(R u79 Z646 79),Z5414,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R (R Z6563 u98 98) u118 118),Z1809,Z1809⟩,⟨(R u120 Z2686 120),(R (R Z7525 u88 88) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3684⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5728 u32 32) u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2030,(R Z6769 u98 98),Z2030,Z2030⟩,⟨(R Z3014 u90 90),Z7674,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4020⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4944 u76 76),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1260,Z6124,Z1260,Z1260⟩,⟨Z2326,Z7101,Z2326,Z2326⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z441 65),Z5206,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R (R Z6395 u88 88) u118 118),Z1496,Z1496⟩,⟨(R u108 Z2498 108),Z7387,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3506⟩,⟨⟨(R Z697 u6 6),(R (R Z5463 u32 32) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1837,Z6604,Z1837,Z1837⟩,⟨(R u63 Z2826 63),(R Z7561 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩,⟨⟨(R Z967 u81 81),(R Z5762 u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6796 u88 88) u98 98),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3061 127),Z7708,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4272 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z5013 u76 76) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1300,Z6168,Z1300,Z1300⟩,⟨(R u38 Z2353 38),Z7124,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3263 127)⟩,⟨⟨Z483,(R (R Z5266 u32 32) u96 96),Z483,Z483⟩,⟨Z1536,Z6459,Z1536,Z1536⟩,⟨Z2541,(R Z7450 u98 98),Z2541,Z2541⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1925 38),Z6652,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 (R (R Z2911 u88 88) u118 118) 120),Z7622,(R u120 (R (R Z2911 u88 88) u118 118) 120),(R u120 (R (R Z2911 u88 88) u118 118) 120)⟩,Z3793⟩,⟨⟨Z1005,Z5828,Z1005,Z1005⟩,⟨Z2130,Z6826,Z2130,Z2130⟩,⟨(R u108 Z3109 108),(R Z7755 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R (R Z4552 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4853 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u81 81),Z5971,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2165 108),Z6859,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3194,Z7812,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5127 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R Z6286 u118 118),Z1393,Z1393⟩,⟨Z2386,Z7167,Z2386,Z2386⟩,Z3359⟩,⟨⟨Z579,(R (R Z5367 u32 32) u96 96),Z579,Z579⟩,⟨Z1736,(R Z6536 u98 98),Z1736,Z1736⟩,⟨(R u113 Z2633 113),(R Z7511 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3649⟩,⟨⟨(R u15 Z763 15),(R (R Z5661 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2007,Z6737,Z2007,Z2007⟩,⟨Z2986,Z7653,Z2986,Z2986⟩,Z3868⟩⟩,⟨⟨⟨Z146,(R Z4904 u76 76),Z146,Z146⟩,⟨(R Z1177 u88 88),(R Z6024 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,Z7074,Z2241,Z2241⟩,(R Z3224 u118 118)⟩,⟨⟨(R u70 Z392 70),Z5188,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6354 u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7319 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨(R u79 Z657 79),(R Z5430 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R Z6568 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z7530 u88 88) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨Z917,(R (R Z5736 u32 32) u96 96),Z917,Z917⟩,⟨Z2035,Z6776,Z2035,Z2035⟩,⟨Z3018,Z7684,Z3018,Z3018⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),(R (R Z4975 u76 76) u90 90),(R (R (R Z193 u66 66) u76 76) u100 100),(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z1280,Z6135,Z1280,Z1280⟩,⟨Z2331,Z7109,Z2331,Z2331⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1505,Z6402,Z1505,Z1505⟩,⟨(R u49 Z2524 49),(R Z7407 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩,⟨⟨(R u70 Z708 70),Z5486,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u38 Z1873 38),Z6617,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7565 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3747⟩,⟨⟨Z977,(R Z5774 u100 100),Z977,Z977⟩,⟨Z2104,(R Z6800 u88 88),Z2104,Z2104⟩,⟨Z3086,Z7727,Z3086,Z3086⟩,(R (R Z4469 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),(R Z5041 u76 76),(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1309 u18 18),Z6243,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u38 Z2359 38),(R Z7128 u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R Z5273 u100 100),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6467,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7486 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R Z5577 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1930 38),Z6670,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R Z7633 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩,⟨⟨(R u82 Z1012 82),Z5849,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2135,Z6831,Z2135,Z2135⟩,⟨(R u108 Z3117 108),(R Z7765 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24180 ok24180)
