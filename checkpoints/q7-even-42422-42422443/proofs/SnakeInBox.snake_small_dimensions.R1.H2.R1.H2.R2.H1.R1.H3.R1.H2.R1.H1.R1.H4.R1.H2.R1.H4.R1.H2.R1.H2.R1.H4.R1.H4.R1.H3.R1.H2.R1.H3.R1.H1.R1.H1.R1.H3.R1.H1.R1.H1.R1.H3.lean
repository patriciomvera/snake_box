import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36667 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 107759387836428) (lf 90117)) (node (lf 56628540203047) (lf 9298059812248247402512) (lf 1098979471933440056) (lf 56628540203047)) (node (lf 47833655336967) (lf 1080976074177642568) (lf 47833655336967) (lf 47833655336967)) (node (lf 1958119) (lf 1004406083345154104) (lf 1958119) (lf 1958119))) (node (node (lf 79174032212100) (lf 3359055) (lf 846758101054357524) (lf 79174032212100)) (node (lf 1466419) (lf 112161863352360) (lf 1466419) (lf 1466419)) (node (lf 120960038027460) (lf 136355548954736) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986913395) (lf 1099000918181838922) (lf 7986913395) (lf 7986913395))) (node (node (lf 85771907383428) (lf 3383707) (lf 846766897147379748) (lf 85771907383428)) (node (lf 9002857885867424645268) (lf 102266258800686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 122607894986764) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 7969732104954111623176) (lf 16712130745) (lf 16712130745))) (node (node (lf 990895282651873428) (lf 1008916278633300040) (lf 846770193803214890) (lf 990895282651873428)) (node (lf 9224227823600260169882) (lf 1117004869988712502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1004411579561197604) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 891794094777597964) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3391789) (lf 134148204101644) (lf 1335443)) (node (lf 31338833158153) (lf 9150548910053085855760) (lf 7969903270327254335548) (lf 31338833158153)) (node (lf 8486466157489772093634) (lf 9150548940839411433544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664420122824) (lf 1004410481660166204) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 13624500363) (lf 3440987) (lf 1098959680724369428) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 927841584031383592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071978770998018190) (lf 118760074371160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1098993765584724050) (lf 2007157) (lf 2007157))) (node (node (lf 2214764553) (lf 927831143905607708) (lf 909817291930681380) (lf 2214764553)) (node (lf 7010591510958326464662) (lf 112162266153012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007638) (lf 118753631862796) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255135803) (lf 6789203534629336137736) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 14362632278) (lf 828760195219259442) (lf 1269911)) (node (lf 4094074909) (lf 918844287629197370) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 1004396186532397094) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 1098968476816801804) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7969741118750436147220) (lf 11074183301)) (node (lf 1053937981793255562) (lf 837755296893321244) (lf 972886377069412422) (lf 1053937981793255562)) (node (lf 12101460473106039095304) (lf 1080981572004216918) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1126030764498567338) (lf 1004418178778546244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706439) (lf 3195235) (lf 7231889378995314442276) (lf 13892706439)) (node (lf 64325255864357) (lf 112163608395816) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 882780300131205128) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 765686706262343688) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6107389979) (lf 11678277678) (lf 6936777503711955402790) (lf 6107389979)) (node (lf 8120639541) (lf 1080976072835465268) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 860290892853379092) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 7305757404690416893960) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 532513) (lf 1135030262339436640) (lf 891810588123512882) (lf 532513)) (node (lf 516155) (lf 963880277192015936) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1098969576328912934) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 891806189405683724) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 6936804515414115024916) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 927853683893977116) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12175328519691862294538) (lf 9150548944137946316878) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 972886383981690950) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 3252619) (lf 6936804524210208047140) (lf 10403094675)) (node (lf 134702322573461) (lf 1117005965339246632) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 1098953083654496264) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 6936642379230459625480) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 91266713518118) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 1099000914557960212) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975676) (lf 909801898767892488) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1466531) (lf 8264952072126085890064) (lf 9002857885863061717048) (lf 1466531)) (node (lf 1630403) (lf 14362001472) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1004406082942500914) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 891813885987192844) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 108858899480588) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1008918476381487120) (lf 9002983986652628320312) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848834) (lf 7896134315027861192776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 1004413779926663224) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576454) (lf 3342673) (lf 882786898073387028) (lf 109960827576454)) (node (lf 92487031301390908245950482) (lf 900818886352863272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14765629636) (lf 8855446079352376918102) (lf 14765629636) (lf 14765629636)) (node (lf 8255332403) (lf 122610042732624) (lf 8255332403) (lf 8255332403))) (node (node (lf 98966516703364) (lf 3506559) (lf 882795692287361060) (lf 98966516703364)) (node (lf 65424633258023) (lf 8265042160611307880494) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 107758515421196) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283577) (lf 6272640657369000624136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778273) (lf 123158993854560) (lf 7969876238833885413418) (lf 778273)) (node (lf 68723839311931) (lf 117659958689846) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 122606553006116) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1098959680723648524) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 6936714443421567451156) (lf 1409359877)) (node (lf 1400875) (lf 9150666003643397701648) (lf 1098981670956695612) (lf 1400875)) (node (lf 8486466157489704943750) (lf 13826097230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549855944) (lf 1004418178241675324) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1946296333) (lf 3244381) (lf 6936723459416915230756) (lf 1946296333)) (node (lf 31339638579221) (lf 1116992771199516712) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192783) (lf 1004384089891045384) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316468) (lf 118754504335448) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5973155861) (lf 1134996726765027356) (lf 90167201890340) (lf 5973155861)) (node (lf 9076653868811560468630) (lf 1080962874132135988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 12818677772) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 801715507710803976) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 15033172035) (lf 7453331380370105925682) (lf 1237135)) (node (lf 95509714830349899919687708) (lf 1135019268766662714) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1013431976714764448) (lf 860290894061338662) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034801) (lf 846767993437601804) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3326269) (lf 6936741465019331723284) (lf 1105927)) (node (lf 2885984269) (lf 900805692213428252) (lf 972888577434910794) (lf 2885984269)) (node (lf 14564270279) (lf 1080987069562355808) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 107764958199876) (lf 8389533805) (lf 8389533805))) (node (node (lf 10035172900632860393480) (lf 3457383) (lf 7748398213060121411620) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 1008916274136809512) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470512451469747699730) (lf 74772159913992) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 882780298318807048) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 12080930868) (lf 7231952430489609371686) (lf 14698127515)) (node (lf 8120639529) (lf 8855364995867386429492) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 8117414143935113560072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092321) (lf 810727101253877776) (lf 1098976173398556722) (lf 6510092321)) (node (lf 1564855) (lf 1135017065582231616) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 93464864358442) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1098971775351734284) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 828743700665794580) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 1080976071224852508) (lf 11745452175) (lf 11745452175)) (node (lf 129207314784459) (lf 119861129461846) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 1004423676470984774) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3449251) (lf 828752496758816804) (lf 14161207443)) (node (lf 101716973625493) (lf 15033172008) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 122605478772748) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 8117233999950018412552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 1135009371618508858) (lf 1098969576329019430) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 12214337590) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 765702102982148132) (lf 121510733389981) (lf 121510733389981)) (node (lf 1153060609204125884) (lf 7969939270536971042824) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6778331173) (lf 900799095143661584) (lf 7969876246530466807864) (lf 6778331173)) (node (lf 1459221259681833026) (lf 16643981376) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1876165) (lf 97862910869554) (lf 1876165) (lf 1876165)) (node (lf 3293461) (lf 972878680487821324) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 115454224498700) (lf 1335429)) (node (lf 127005875364007) (lf 8043708236831480463376) (lf 882808886426894396) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 117661166649416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1004421476508172344) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3277139) (lf 9002902902068126203924) (lf 2885787659)) (node (lf 133602945179827) (lf 963869282075574312) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523106831) (lf 9150593986731289870426) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 134148203995216) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 7453376408669798318116) (lf 5838921751)) (node (lf 101717107957911) (lf 123156980039726) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 122608834625548) (lf 8120901705) (lf 8120901705)) (node (lf 17249018073) (lf 7969741112153366380552) (lf 17249018073) (lf 17249018073))) (node (node (lf 778263) (lf 13825761358) (lf 990885382684540970) (lf 778263)) (node (lf 8389107771) (lf 8265123229802647207990) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 972867685841567780) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 846766893925957644) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 738671708118220820) (lf 2483134469)) (node (lf 7181131819) (lf 10469310492) (lf 891820483728162884) (lf 7181131819)) (node (lf 40136939708425) (lf 1117005970976735310) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 103361341284412) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3375457) (lf 747687703466000420) (lf 5301985295)) (node (lf 64325524299827) (lf 13690732584) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750363153) (lf 860278797419986952) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320629) (lf 1099000919121363032) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330573028833030750228) (lf 13086752808) (lf 972867686713983012) (lf 10330573028833030750228)) (node (lf 4362543159) (lf 109963242962996) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961242) (lf 134155384815628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 7305739390291907379208) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 16107044931) (lf 8117414167024857743410) (lf 1826959)) (node (lf 139100905971869) (lf 123157785346106) (lf 139100905971869) (lf 139100905971869)) (node (lf 942181) (lf 1004413778718703654) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 91264834125836) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 6789203541226405904404) (lf 2617368583)) (node (lf 7315218445) (lf 1116978477548437532) (lf 1098997064119550032) (lf 7315218445)) (node (lf 119310502109321) (lf 1135043459230433400) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960527) (lf 1099000917779185732) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715081) (lf 3457393) (lf 6789203550022498926628) (lf 10805715081)) (node (lf 101716973740197) (lf 1671208) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605092909203) (lf 945830694914506760) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 972852292208394248) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 900819991971561526) (lf 828753598149492774) (lf 14698111115)) (node (lf 136351858475188) (lf 123157382692916) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057755) (lf 972882532805312532) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 882780299124572168) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 123156108116112) (lf 112159850037264) (lf 990889781804892210) (lf 123156108116112)) (node (lf 96718788228421268288241696) (lf 123158993305664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 105014769844266) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 891810587452260364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751537157) (lf 3342663) (lf 828743702544842772) (lf 2751537157)) (node (lf 131403384971407) (lf 117658213859356) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410416439435) (lf 138552827412566) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 1099000917913403462) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 828752498637864996) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 1008923970718318632) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 105014500835340) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 6272631650169745866760) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730843) (lf 117658683621440) (lf 6936804527508742930474) (lf 121508719730843)) (node (lf 102816351084699) (lf 918844287360761910) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 860288694903832612) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 1098953083654602760) (lf 1056863) (lf 1056863))) (node (node (lf 125355399856260) (lf 1008885487811166224) (lf 891813888537444408) (lf 125355399856260)) (node (lf 1459221259480481796) (lf 1117015860944044096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15369543845) (lf 972875382422962226) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 882808885621522444) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 134148203872268) (lf 1335431)) (node (lf 1035927981061849222) (lf 123154966773776) (lf 9002893916859104002108) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 136352864600136) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081637) (lf 1098979471933562936) (lf 16712081637) (lf 16712081637))) (node (node (lf 11476787339) (lf 3424599) (lf 945837292856688660) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 1135006070465789992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717199) (lf 105013293342740) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 1004421478253002834) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 1008895936393117712) (lf 891802893421166628) (lf 14429642887)) (node (lf 135802102669463) (lf 819754092523339828) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 115461539381260) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812229816) (lf 6936741458422261956616) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319063) (lf 1008919577168183374) (lf 6936804531906789441586) (lf 1319063)) (node (lf 68723839311925) (lf 112162668806202) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332287299617) (lf 90167202013220) (lf 53332287299617) (lf 53332287299617)) (node (lf 1958111) (lf 90165322481676) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 6789149498030877360148) (lf 4630814725)) (node (lf 129204361715851) (lf 95667980976156) (lf 972885277557784644) (lf 129204361715851)) (node (lf 48933703852101) (lf 16107798640) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 1004411581708681284) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3490145) (lf 9002758795676143108132) (lf 13892722831)) (node (lf 33538930286629) (lf 123151745286184) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396644407632502259728) (lf 1004403881100640264) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905641205941) (lf 134155384815724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269787) (lf 1335336) (lf 6789167522324991524902) (lf 1269787)) (node (lf 8120639543) (lf 927853685504589876) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 1004393986301149204) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 8117396129536604045320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214830097) (lf 1117010366271782998) (lf 882803388868755506) (lf 2214830097)) (node (lf 138551150198940) (lf 9298167921729048674362) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 1004423674323501094) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 1098969576328445964) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 801722102901522452) (lf 10134560903)) (node (lf 7315365901) (lf 109961632350236) (lf 7315365901) (lf 7315365901)) (node (lf 1663051) (lf 131955220676686) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 108858027147334) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3178869) (lf 7453286336677250744356) (lf 3422724115)) (node (lf 103915996995733) (lf 136353133035560) (lf 103915996995733) (lf 103915996995733)) (node (lf 1089990970752647314) (lf 1004421473286946824) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 6051198663690790535176) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1008906383028650038) (lf 7969885243834116915238) (lf 15944730714125)) (node (lf 1531963) (lf 8855401024664405458996) (lf 1531963) (lf 1531963)) (node (lf 1567320846489067610) (lf 81371108728852) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224719037) (lf 891787498379329544) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 417827) (lf 1080943082922639376) (lf 846777890384609336) (lf 417827)) (node (lf 581699) (lf 13825065024) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 97863783038988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899282953) (lf 3244363) (lf 7453331363877431509012) (lf 4899282953)) (node (lf 1425552) (lf 136349911810076) (lf 1425552) (lf 1425552)) (node (lf 8634058123378647646346) (lf 138553095848026) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706640) (lf 1004421477716131914) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 3557007381) (lf 3416479) (lf 846766895268331556) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 1117015860944044072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 97860763140108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710125068344) (lf 7231862342004387381256) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121508719730837) (lf 136350381572160) (lf 7969822195638356869162) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 8265042165009354391606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 882810541331480612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 801722100888010764) (lf 974959) (lf 974959))) (node (node (lf 30239724216359) (lf 7896107262643771342864) (lf 945857082321141816) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 927853686846767176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 105015306715186) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 1098981670956531724) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 1098986069003108364) (lf 155653)) (node (lf 56628540137479) (lf 927853683088670736) (lf 945857084065988664) (lf 56628540137479)) (node (lf 56629748359175) (lf 1117004871196672072) (lf 56629748359175) (lf 56629748359175)) (node (lf 2023655) (lf 882806688410271800) (lf 2023655) (lf 2023655))) (node (node (lf 900799099506311300) (lf 3178833) (lf 9002857866071852417044) (lf 900799099506311300)) (node (lf 32439284424723) (lf 11677319208) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758972100) (lf 138554572243056) (lf 13758972100) (lf 13758972100)) (node (lf 8255348851) (lf 115455096930384) (lf 8255348851) (lf 8255348851))) (node (node (lf 98966516703378) (lf 3408255) (lf 9002857874867945439268) (lf 98966516703378)) (node (lf 1499191) (lf 11677466670) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 105015977410572) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 8117306057544056471560) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990895282853224596) (lf 113263389204558) (lf 7969840210036866383914) (lf 990895282853224596)) (node (lf 1548349) (lf 8265069186607118663734) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 909817291058266148) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 81369229328396) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 1333096278779019300) (lf 8265123208911926280208) (lf 9002920938456868274236) (lf 1333096278779019300)) (node (lf 7896134315035445444742) (lf 8265123239698251857992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355549855972) (lf 1004411581171810364) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 909820593553129611) (lf 3490139) (lf 6272640672762163413028) (lf 909820593553129611)) (node (lf 1482805) (lf 12214255656) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 105012487356424) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 1099000918718709842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5972959253) (lf 10940022812) (lf 9002920925262728740900) (lf 5972959253)) (node (lf 9076653869361651925158) (lf 12080119860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 122610042732556) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599027) (lf 6936777487219280986120) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 14362001475) (lf 9002839868166017318962) (lf 1269903)) (node (lf 8389107765) (lf 109963645616186) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961569) (lf 860285396503117862) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 765703198936973324) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 747678909252026388) (lf 13221666949)) (node (lf 1053944578863022218) (lf 7379535384781250838556) (lf 108858899562566) (lf 1053944578863022218)) (node (lf 119310502125765) (lf 1117010369023246422) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194667) (lf 972885278027612228) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892968591) (lf 3260771) (lf 7305676355290286866468) (lf 13892968591)) (node (lf 64325255864341) (lf 927851479636181032) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033618214931) (lf 891817738707189768) (lf 50033618214931) (lf 50033618214931)) (node (lf 1117027414004498612) (lf 801715503818178568) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 7969795171841569341478) (lf 10537361555)) (node (lf 4362543145) (lf 1135019268364009524) (lf 4362543145) (lf 4362543145)) (node (lf 120410684874907) (lf 1004406080929234964) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 846751502105542664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 794657) (lf 702640711002193936) (lf 891810590002561074) (lf 794657)) (node (lf 516151) (lf 1008916274136809536) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1099000915765919782) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 93463857414156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 7231952420594004721684) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 13691486236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410416455883) (lf 8265123242996786741326) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 972886377539240006) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3375481) (lf 7231952429390097743908) (lf 12013707411)) (node (lf 103916265447589) (lf 1135020364117164072) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1099000913752653832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1008908582051905594) (lf 945847188461338662) (lf 51131384569877)) (node (lf 94905178124557991190806554) (lf 900819985864589366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218715) (lf 860278799299035172) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345000124) (lf 972852292208951304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 819734301314039824) (lf 7305793459875714990136) (lf 1351717)) (node (lf 1663171) (lf 14630469696) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1004410480989077554) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 909828284765110284) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1098987168514752524) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1080976070419546128) (lf 1098979471933669432) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 8043708267617806041160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 101161445752888) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576452) (lf 3162451) (lf 9002893894868871446548) (lf 109960827576452)) (node (lf 92487031319405306755432466) (lf 112162266054696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 120952655151184) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 819744752043212816) (lf 7969876235535350530084) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 13691633710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 122608700391436) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114393) (lf 6789149491433807593480) (lf 16712114393) (lf 16712114393))) (node (node (lf 221207) (lf 131955086876784) (lf 882798992701292586) (lf 221207)) (node (lf 4094124085) (lf 119858981978166) (lf 4094124085) (lf 4094124085)) (node (lf 1843423) (lf 945846088077295652) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 747687700647411724) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 7231862348601457147924) (lf 2483101701)) (node (lf 3959808043) (lf 810733698323644444) (lf 972880880853516348) (lf 3959808043)) (node (lf 1646665) (lf 963883583645859918) (lf 1646665) (lf 1646665)) (node (lf 136355549839560) (lf 972882535489667132) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 7231871364596804927524) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 1135007169977434152) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 860277697908342792) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798452) (lf 122610042896472) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5973155849) (lf 98966985670696) (lf 1098968476817162276) (lf 5973155849)) (node (lf 1515577) (lf 1135006070465888308) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 14966161420) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 9002812823478508863496) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 15033983072) (lf 846774591849726002) (lf 1564823)) (node (lf 103916399665309) (lf 113262180548666) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564941984) (lf 1004406082137194534) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 882796790993436684) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 7969759133148945661972) (lf 1006706695)) (node (lf 7315218469) (lf 112160655540252) (lf 1098989367538319434) (lf 7315218469)) (node (lf 119310502125705) (lf 1117015866581385312) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314408036) (lf 107759388057668) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035389081661512728584) (lf 3244397) (lf 7969759141945038684196) (lf 10035389081661512728584)) (node (lf 64324987297813) (lf 1080973869248479272) (lf 64324987297813) (lf 64324987297813)) (node (lf 12470512453668770955282) (lf 105012487913480) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147507) (lf 891787497707765768) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627475) (lf 1008905283517022260) (lf 828753596270444582) (lf 12550627475)) (node (lf 94300641436780481776877608) (lf 9298086853637220974644) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956933029609626) (lf 81370236452884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 846751503984590856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 819734300642836496) (lf 945853785531105330) (lf 10805813393)) (node (lf 1564847) (lf 113263388508224) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1004418177033715754) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 828760191729549324) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3227975) (lf 7748461254658811691028) (lf 1122313)) (node (lf 16040452267) (lf 1135019266753396764) (lf 16040452267) (lf 16040452267)) (node (lf 120410282221707) (lf 123159664394326) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 108858899685446) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 3473785) (lf 7748461263454904713252) (lf 12013756563)) (node (lf 134702591025317) (lf 16107044904) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 105014366601228) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 666607518889443336) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 13691543616) (lf 6789203553321033809962) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 1008906378532094006) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 1004396186398179364) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 8117513223126915891208) (lf 1056891) (lf 1056891))) (node (node (lf 88255274414891845003001860) (lf 112159850233872) (lf 882806689282687032) (lf 88255274414891845003001860)) (node (lf 1459205866317692932) (lf 16912449600) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1876133) (lf 122607492530226) (lf 1876133) (lf 1876133)) (node (lf 3326229) (lf 990893079265738764) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 118753162035212) (lf 1597573)) (node (lf 819750800901554310) (lf 9298086833846011674640) (lf 7969876248729490063420) (lf 819750800901554310)) (node (lf 118211393167559) (lf 119860189937736) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081639) (lf 1004423675531460664) (lf 16712081639) (lf 16712081639))) (node (node (lf 5033271307) (lf 3293523) (lf 909808495837659156) (lf 5033271307)) (node (lf 133603213615283) (lf 981883680853491752) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929432590) (lf 9298167939321234718810) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 134155384815696) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 10939924496) (lf 891802891542118436) (lf 12282159251)) (node (lf 135802102669491) (lf 131953073193006) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900407449987498056) (lf 111063492804620) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018041) (lf 8117315064743311228936) (lf 17249018041) (lf 17249018041))) (node (node (lf 778255) (lf 13825065027) (lf 93465736773674) (lf 778255)) (node (lf 68723570860061) (lf 8855446061760190873654) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 1004421475165995044) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 882795691481792524) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 7969732111551181389844) (lf 4630618117)) (node (lf 32438747488267) (lf 1116978477548240924) (lf 7969885260326791331908) (lf 32438747488267)) (node (lf 48933703852103) (lf 14362968150) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742763) (lf 103361341546556) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3408225) (lf 7969741127546529169444) (lf 9731956875)) (node (lf 29140480991253) (lf 113254932676648) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843385361) (lf 1004393985495842824) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664576181) (lf 122610311331932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028832359645192) (lf 109955994943523) (lf 9002983975657512042532) (lf 10330573028832359645192)) (node (lf 66524816023607) (lf 8265042163909842763828) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 738671709124853780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 7453313342881852227592) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 16644333688) (lf 846774593728774194) (lf 8191210140627507527822)) (node (lf 103916332548252) (lf 131953878499386) (lf 103916332548252) (lf 103916332548252)) (node (lf 876647) (lf 122606687223846) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 945847186716147724) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 6936777493816350752788) (lf 4764852231)) (node (lf 4093943821) (lf 1134992876326354972) (lf 134148204101712) (lf 4093943821)) (node (lf 13490495625) (lf 117661569302606) (lf 13490495625) (lf 13490495625)) (node (lf 7449927759) (lf 909835982755938374) (lf 7449927759) (lf 7449927759))) (node (node (lf 87970662170760) (lf 3482023) (lf 6936777502612443775012) (lf 87970662170760)) (node (lf 101716973740181) (lf 117661435084840) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970954113218) (lf 1004418174752014344) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 990866690986311688) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 846767996659007526) (lf 14698373275)) (node (lf 136351858475188) (lf 131953475846196) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555816989) (lf 972858889748545556) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 7969876220142187741192) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 303139) (lf 927820693310341136) (lf 1098976173398786098) (lf 303139)) (node (lf 11806492703664705601568) (lf 131955086458944) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 93465736896554) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 97861903990796) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751602697) (lf 3424585) (lf 9002839851673342902292) (lf 2751602697)) (node (lf 131403384938639) (lf 119857237147676) (lf 131403384938639) (lf 131403384938639)) (node (lf 8634058124478226456770) (lf 123159932829786) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657386792662171728) (lf 111057050402890) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1220629) (lf 3219847) (lf 9002839860469435924516) (lf 1220629)) (node (lf 134702859460757) (lf 1135024762163740712) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 122606686879756) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 6567779555349635563528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638229) (lf 119857706909760) (lf 7231952432688632627242) (lf 103914654638229)) (node (lf 138001260109995) (lf 7600959378354602573878) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053652125) (lf 1004403882979688484) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007735) (lf 738671705165299724) (lf 1007735) (lf 1007735))) (node (node (lf 1026919682161262724) (lf 1116971880478670864) (lf 909828285167910968) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 1135030259721961536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1004421476105519154) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 103359462211596) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 990910671452045324) (lf 1204363)) (node (lf 31338833174565) (lf 136349106503696) (lf 891816085681651772) (lf 31338833174565)) (node (lf 118210990497927) (lf 138551887888456) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175112393) (lf 1099000916973879352) (lf 16175112393) (lf 16175112393))) (node (node (lf 13624270987) (lf 3490135) (lf 972858890620960788) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 100059853537320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071978770998051014) (lf 107764958093380) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 1116982327450206224) (lf 9002902910864219226148) (lf 14429905047)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 115455096930316) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056315) (lf 765686708812726280) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 1117005968225271886) (lf 7231952437086679138354) (lf 1319055)) (node (lf 4362575901) (lf 12482773050) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095537184) (lf 122606553235492) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 945846087204503564) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 6936723450620822208532) (lf 10000343173)) (node (lf 129205167022219) (lf 98966515908636) (lf 107759387934788) (lf 129205167022219)) (node (lf 44535120437257) (lf 16644669560) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3514795) (lf 6567806592340562624548) (lf 11745222795)) (node (lf 33538930286613) (lf 131948912050216) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226540187664) (lf 846751500964691976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104664461493) (lf 666607512983797768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959660571) (lf 117658683621416) (lf 6936741474914936373286) (lf 3959660571)) (node (lf 35737953542185) (lf 13691682868) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 828737105475076104) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 7969876243231931924530) (lf 4362346525)) (node (lf 138551150149788) (lf 112163608395840) (lf 138551150149788) (lf 138551150149788)) (node (lf 106994141370981130044981282) (lf 105014501408806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 828755793682972684) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 7969795161945964691476) (lf 11208302727)) (node (lf 1351112876378849292) (lf 8043681221830785957916) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 12175328519692063694914) (lf 136353267253326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 122608834707526) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3277173) (lf 801730898994544676) (lf 5570207763)) (node (lf 134702859460787) (lf 13825065000) (lf 134702859460787) (lf 134702859460787)) (node (lf 8929206034056095482002) (lf 1004423672310235144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 6124985639985762959368) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069845) (lf 1116992774085738550) (lf 891803992932794406) (lf 51129237069845)) (node (lf 32439015923739) (lf 9298122882434240004148) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567305453124927516) (lf 81371108990996) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224522429) (lf 7748524298456525225992) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1351843) (lf 1116971880478474256) (lf 7748479288848530505784) (lf 1351843)) (node (lf 614467) (lf 1008919572671742016) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1004403883919212594) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1098976173398310924) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 846758099175309332) (lf 79791760605864921497911300)) (node (lf 1966254) (lf 138548935098396) (lf 1966254) (lf 1966254)) (node (lf 8634058124478159274122) (lf 131956428636256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 111057922941002) (lf 1974511) (lf 1974511))) (node (node (lf 10182836931262867980292) (lf 3506557) (lf 7748479277853414228004) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 1135030259721961512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 105015306240012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130805) (lf 7305649318299359805448) (lf 16712130805) (lf 16712130805))) (node (node (lf 846764701413228692) (lf 136352529055808) (lf 828755797172748330) (lf 846764701413228692)) (node (lf 9224227824150620029098) (lf 8855337975369133785142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9298167940976811278492) (lf 882795693293994020) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974943) (lf 828743699054886924) (lf 974943) (lf 974943))) (node (node (lf 30239321546759) (lf 8043681215233716191248) (lf 972878680488017976) (lf 30239321546759)) (node (lf 1026932878448541828) (lf 13691846728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 97863783407666) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 891820483057057804) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 108857020432396) (lf 286725)) (node (lf 88858040197222780681601030) (lf 13691387920) (lf 9002956965054864048184) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1135019269706186824) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892551) (lf 1004410481391730744) (lf 1892551) (lf 1892551))) (node (node (lf 900799099506311300) (lf 3211601) (lf 882786896194338836) (lf 900799099506311300)) (node (lf 63225878470707) (lf 819754091852234792) (lf 63225878470707) (lf 63225878470707)) (node (lf 14765629642) (lf 138555109113976) (lf 14765629642) (lf 14765629642)) (node (lf 7852679251) (lf 122609640030288) (lf 7852679251) (lf 7852679251))) (node (node (lf 98966046916740) (lf 3441023) (lf 7305793448880598712356) (lf 98966046916740)) (node (lf 31339772796967) (lf 918844286823890990) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 122608163454988) (lf 6510288983) (lf 6510288983)) (node (lf 17249018101) (lf 738665112927502344) (lf 17249018101) (lf 17249018101))) (node (node (lf 270363) (lf 1671331) (lf 846770195682263082) (lf 270363)) (node (lf 4362575931) (lf 8855364996966898057270) (lf 4362575931) (lf 4362575931)) (node (lf 778331) (lf 1004413778584485924) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 972858889278226444) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3408175) (lf 6567779561946705330196) (lf 1089541)) (node (lf 1333096278779019272) (lf 9150593946049359642640) (lf 972880879511273532) (lf 1333096278779019272)) (node (lf 8486430125394151096454) (lf 9150593976835685220424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131956832239816) (lf 103360469008444) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1140957195) (lf 3539291) (lf 6567788577942053109796) (lf 1140957195)) (node (lf 33538930286643) (lf 1008906378532012072) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843434569) (lf 74773166129160) (lf 62127843434569) (lf 62127843434569)) (node (lf 112434676557187077582389300) (lf 990910678095855704) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3825377289) (lf 1008895937198424092) (lf 972867685371740196) (lf 3825377289)) (node (lf 9076653869361651925142) (lf 963869282075672628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 120959097602060) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599019) (lf 801715505831755784) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 14631067738) (lf 7231970451485188653106) (lf 1564827)) (node (lf 68723570810909) (lf 9298059835337991585850) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 860288695038050342) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067553) (lf 801731996492808204) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 9002758786880050085908) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 918836589034422300) (lf 972886378411655238) (lf 8633913991695749628042)) (node (lf 13490512069) (lf 1135024767532761174) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 1004421477313478724) (lf 8389501035) (lf 8389501035))) (node (node (lf 1187857) (lf 3309923) (lf 7453250307880231714852) (lf 1187857)) (node (lf 33538661720085) (lf 13422362664) (lf 33538661720085) (lf 33538661720085)) (node (lf 12470512453668972421186) (lf 891787499385962504) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1135041812513980596) (lf 828737101985054728) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537361547) (lf 98966985769012) (lf 801732000385220646) (lf 10537361547)) (node (lf 66524816023593) (lf 113261777895476) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 1004410478975811604) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 7748479262460251439112) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346513) (lf 85771570872336) (lf 9002902918560800620594) (lf 4362346513)) (node (lf 516143) (lf 1080973869248479296) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1004400584847409194) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 972870983906312204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 7305739396888977145876) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 963882480913006620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 129206509478091) (lf 9150593980134220103758) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 1004421477447696454) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3408249) (lf 7305739405685070168100) (lf 14161191059)) (node (lf 103916265447573) (lf 14362001448) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 105013292728332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 666607517010395144) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 1080966176089964602) (lf 972868786225610790) (lf 51131384569869)) (node (lf 103916399648939) (lf 112162400370742) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1004393987374891044) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606779068) (lf 74774039101448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3557105701) (lf 7379517363785671557136) (lf 882806687403638840) (lf 3557105701)) (node (lf 1728707) (lf 15033172032) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1004411580500721714) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 101160438923276) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 111056043720716) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1117004867438575632) (lf 7305793462074738245692) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8265069196502723313736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1004418177973239864) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3195219) (lf 891794095449096212) (lf 1138699)) (node (lf 102816619602099) (lf 927840484519739432) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139655) (lf 9150666042126304673878) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 12818677840) (lf 16577896691) (lf 16577896691))) (node (node (lf 450583) (lf 89619861864464) (lf 882795694166409252) (lf 450583)) (node (lf 93696104730989123407757334) (lf 113261375242286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 108864469516300) (lf 6510288969) (lf 6510288969)) (node (lf 16712114361) (lf 6936723444023752441864) (lf 16712114361) (lf 16712114361))) (node (node (lf 778267) (lf 136353133387896) (lf 891806191956049962) (lf 778267)) (node (lf 33539064504349) (lf 123157516910646) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 765702099425329164) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 7305649324896429572116) (lf 4630585349)) (node (lf 7181033515) (lf 85766202261532) (lf 9002983988851651575868) (lf 7181033515)) (node (lf 44535120453701) (lf 1008919579919646798) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1004421476776607804) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3293533) (lf 7305658340891777351716) (lf 1171471)) (node (lf 33538661834789) (lf 12482723880) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434513) (lf 738665112055087112) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250566708) (lf 1098997069152944216) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10330428900450144256008) (lf 100066497314856) (lf 945846088949710884) (lf 10330428900450144256008)) (node (lf 3825655861) (lf 918844287226544180) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 134153237331980) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 6936804508817045258248) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 16107044899) (lf 7748479285549995622450) (lf 1826967)) (node (lf 139100906021045) (lf 117660227125306) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564909216) (lf 882810541465698342) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 891803990382395404) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 765693307761541140) (lf 2617319431)) (node (lf 4093992973) (lf 10469507100) (lf 972892974139195472) (lf 4093992973)) (node (lf 13490512009) (lf 1135030265090900064) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 122608700719172) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512712200) (lf 3285391) (lf 765702103854563364) (lf 10035389081661512712200)) (node (lf 93089501971846011145191444) (lf 1117002666804314152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 133605361377491) (lf 74773166686216) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 909801896485683208) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 837769597188259894) (lf 7969822193439333613606) (lf 14698111123)) (node (lf 136901614297269) (lf 117659824472116) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 122605479264276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 9002857859474782650376) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 79169132494864) (lf 972875383295377458) (lf 15100813469)) (node (lf 11806208975238779568160) (lf 1671232) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 972882534281707562) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 846774590507466764) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1140924423) (lf 3260743) (lf 7969822183543728963604) (lf 1140924423)) (node (lf 11745419407) (lf 113260167282716) (lf 11745419407) (lf 11745419407)) (node (lf 129206375243915) (lf 131955757547606) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129856946257) (lf 122608834936902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161240211) (lf 3506553) (lf 7969822192339821985828) (lf 14161240211)) (node (lf 134702591025301) (lf 16643981352) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 90166329114636) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 9002677715489687502856) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 103914386186389) (lf 113260637044800) (lf 6936777505910978658346) (lf 103914386186389)) (node (lf 138001394393259) (lf 1116992771199598646) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218701) (lf 801730900001177636) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056887) (lf 972852293551194120) (lf 1056887) (lf 1056887))) (node (node (lf 98967120789636) (lf 927820693310537744) (lf 891813886658396216) (lf 98967120789636)) (node (lf 11953940559313576148996) (lf 1008926169741606976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1004418177570586674) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 101162317971468) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 120952453726220) (lf 1138823)) (node (lf 1035927981531652258) (lf 117657408552976) (lf 8117450201319434911804) (lf 1035927981531652258)) (node (lf 127007486189767) (lf 123158724870216) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175128777) (lf 101162318028856) (lf 16175128777) (lf 16175128777))) (node (node (lf 2885804043) (lf 3359063) (lf 81371108868116) (lf 2885804043)) (node (lf 102816619585683) (lf 1008905279020367912) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717255) (lf 9150666047623862812768) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 972892981051457618) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 13087408144) (lf 7969885242734605287460) (lf 14429642899)) (node (lf 101717107859607) (lf 136351119769646) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 122609103093772) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956054201) (lf 747672312182259720) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86441664369572614215221262) (lf 963883580894396494) (lf 972870985248866346) (lf 86441664369572614215221262)) (node (lf 4362575925) (lf 9150593966940080570422) (lf 4362575925) (lf 4362575925)) (node (lf 53332555800657) (lf 1004423674189283364) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 891802890870751244) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 738671709997269012) (lf 2483200005)) (node (lf 102816082649227) (lf 1134992876326158364) (lf 891820485607211076) (lf 102816082649227)) (node (lf 44535120453641) (lf 14631403610) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 1099000917242314812) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3440993) (lf 8117315080136474017828) (lf 9731956871)) (node (lf 64324987412517) (lf 524328) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192721) (lf 828737102455177224) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028833030750216) (lf 109962102112296) (lf 1098968476817391652) (lf 10330573028833030750216)) (node (lf 3825655849) (lf 8855337974269622157364) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 1004392886789505044) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 828737103596027912) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 1008923975214694486) (lf 9002857882564526833714) (lf 1318945)) (node (lf 138551150198964) (lf 8265123232001670463546) (lf 138551150198964) (lf 138551150198964)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 972868784883023884) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 7231925398996240449556) (lf 4765048839)) (node (lf 7315365925) (lf 918844285615931420) (lf 990910672525819992) (lf 7315365925)) (node (lf 14564270217) (lf 119860592590926) (lf 14564270217) (lf 14564270217)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3506545) (lf 7231925407792333471780) (lf 1204243)) (node (lf 134702591025331) (lf 123158993305640) (lf 134702591025331) (lf 134702591025331)) (node (lf 981902380672499858) (lf 972882532000006152) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 74774038544392) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 12215148598) (lf 7969876236634862157862) (lf 8043618171440365453450)) (node (lf 16644513974) (lf 136351522422836) (lf 16644513974) (lf 16644513974)) (node (lf 68725718605853) (lf 1004421474092253204) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 882780301003620360) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 319523) (lf 9664004112) (lf 7231970454783723536440) (lf 319523)) (node (lf 11806492703664705568800) (lf 136353133035584) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 122606955888682) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 945853783786012684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 3162443) (lf 7231970434992514236436) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 123155772080156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043708269824413548682) (lf 131956025983066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242064) (lf 1004418179181199434) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1946329107) (lf 3375485) (lf 7305757420083579682852) (lf 1946329107)) (node (lf 134702322458773) (lf 1008926169741606952) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 105014769303564) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 6789140484234552836104) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 121506840682645) (lf 123156241842240) (lf 828755795293700138) (lf 121506840682645)) (node (lf 138001260109979) (lf 109963377180726) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520908) (lf 846766896274964516) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007727) (lf 747678904554258444) (lf 1007727) (lf 1007727))) (node (node (lf 1026919682161262724) (lf 918844284810625040) (lf 7969903268128231079992) (lf 1026919682161262724)) (node (lf 1026932878649893058) (lf 1117024657037197376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 1004423675128807474) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 972880879511109644) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 118754504278028) (lf 1335435)) (node (lf 22542605918217) (lf 138548129792016) (lf 7969885255928744820796) (lf 22542605918217)) (node (lf 127008023109831) (lf 8265105225299742343240) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711983305) (lf 882808885621547068) (lf 16711983305) (lf 16711983305))) (node (node (lf 11476885643) (lf 3277145) (lf 9002983966861419020308) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 900819985864507432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999912930287337614) (lf 122608834625599) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 115455969452114) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 837759151358033948) (lf 7969903257133114802212) (lf 963870385950048390)) (node (lf 135801968418983) (lf 102266661453876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570696) (lf 122609640030220) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615707) (lf 7969759126551875895304) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 1135020366734786638) (lf 828760193340211250) (lf 1564833)) (node (lf 8389140541) (lf 1008908577555349562) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095471648) (lf 1098968476817285156) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 972867685371379724) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074084997) (lf 3326265) (lf 7453232284685629177876) (lf 11074084997)) (node (lf 837765199679471754) (lf 918834390011133980) (lf 972885278900027460) (lf 837765199679471754)) (node (lf 48933166948361) (lf 16913105020) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 107758515519556) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3539297) (lf 6789167521225479897124) (lf 13892706443)) (node (lf 64325524332597) (lf 136347495432232) (lf 64325524332597) (lf 64325524332597)) (node (lf 12396716473473078771728) (lf 846751503112175624) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135043461982863588) (lf 738665108095467528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 123156241842216) (lf 7969759143044550311974) (lf 6107144219)) (node (lf 4362543157) (lf 963882482523619380) (lf 4362543157) (lf 4362543157)) (node (lf 121510733373595) (lf 1004400583371014164) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 9002839845076273135624) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830173) (lf 1080987066810892384) (lf 882803390747803698) (lf 6509830173)) (node (lf 1564735) (lf 927851479636181056) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 122606687453222) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 846770192460890124) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 801722104780570644) (lf 13355786375)) (node (lf 1433647) (lf 8265042150715703230492) (lf 1433647) (lf 1433647)) (node (lf 12175256455500754599946) (lf 138552290541646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 945864779774967878) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 3309941) (lf 7969795170742057713700) (lf 5570453523)) (node (lf 99517816152213) (lf 1008919572671741992) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 74774039224328) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 6272559592575707807752) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 102265520652346) (lf 909818391442309158) (lf 18143888187405)) (node (lf 67623924949035) (lf 8855446060660679245876) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861148) (lf 122605479493652) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 7969885227341442498568) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368227) (lf 7379508356586416799760) (lf 7969840217733447778360) (lf 1368227)) (node (lf 680003) (lf 1080977167783411776) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 846774590708875314) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 846777889042399244) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 7748479269057321205780) (lf 110510650499207)) (node (lf 16107552912) (lf 8265105201110486532124) (lf 16107552912) (lf 16107552912)) (node (lf 121509793849541) (lf 136354475212896) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105585) (lf 122609103372362) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626117) (lf 3539325) (lf 7969840206738331500580) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 122607492284428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554745) (lf 7453223270889304653832) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084564) (lf 138549404860480) (lf 9002839863767970807850) (lf 990879889489084564)) (node (lf 9224227824150620029082) (lf 13691699254) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763637916) (lf 1004410480049553444) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 909407) (lf 846758097832804364) (lf 909407) (lf 909407))) (node (node (lf 56628540153895) (lf 8265042144118633463824) (lf 990893079265935416) (lf 56628540153895)) (node (lf 1630279) (lf 963882483865796680) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 122607492759602) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 107757508788236) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 972886377069330444) (lf 90119)) (node (lf 88859811120685952419553314) (lf 963882480107700240) (lf 972878681830260792) (lf 88859811120685952419553314)) (node (lf 47834057990151) (lf 113263120072776) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892519) (lf 1004411580903374904) (lf 1892519) (lf 1892519))) (node (node (lf 109960357789828) (lf 3244369) (lf 7969876226739257507860) (lf 109960357789828)) (node (lf 92487031319406406334308386) (lf 98960341893160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 120960038027460) (lf 8265123247394833252438) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 118753631862864) (lf 7852679219) (lf 7852679219))) (node (node (lf 810733704834072708) (lf 3473791) (lf 7453367401470543560740) (lf 810733704834072708)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 107764957872140) (lf 5973401673) (lf 5973401673)) (node (lf 141303956283609) (lf 9002749773083725561864) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270359) (lf 1671363) (lf 9002857878166480322602) (lf 270359)) (node (lf 35738222026781) (lf 9150512902146787754038) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 90166329475108) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 81371108376588) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3440943) (lf 6789140490831622602772) (lf 872488965)) (node (lf 1333096278779002888) (lf 9298167898639304491024) (lf 103361341423676) (lf 1333096278779002888)) (node (lf 8486466154191170060422) (lf 9298167929425630068808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136354878750920) (lf 122608163618876) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1946263563) (lf 3178845) (lf 6789149506826970382372) (lf 1946263563)) (node (lf 31339638579237) (lf 1080963973643681832) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 122604673400840) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936103172250681396) (lf 118760074477656) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5972860937) (lf 1080953531236483100) (lf 990882084149657636) (lf 5972860937)) (node (lf 9076653869361651826838) (lf 1008905279020466228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007624) (lf 122610311200780) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599003) (lf 7969795155348894924808) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 15033720928) (lf 7305757427780161077298) (lf 1826971)) (node (lf 8389107741) (lf 13691732026) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 1004403883113906214) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067521) (lf 828753594659684364) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 882795696851320965) (lf 3522875) (lf 6789167512429386874900) (lf 882795696851320965)) (node (lf 4093992997) (lf 9297996768450533867548) (lf 1098987168515063878) (lf 4093992997)) (node (lf 110514274869385) (lf 1008926176989413466) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 1004423676336767044) (lf 7584194661) (lf 7584194661))) (node (node (lf 44531361882121) (lf 3342691) (lf 765702101975515172) (lf 44531361882121)) (node (lf 64325524299813) (lf 963880277192015912) (lf 64325524299813) (lf 64325524299813)) (node (lf 12470404365078690807826) (lf 1004411577682149384) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1135043461982748852) (lf 846751500762972168) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12550643867) (lf 927840490224205876) (lf 6936804525309719674918) (lf 12550643867)) (node (lf 8120705081) (lf 8265069185507607035956) (lf 8120705081) (lf 8120705081)) (node (lf 138003407790235) (lf 1004411578487455764) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 7969840191345168711688) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830161) (lf 9297861653864642740240) (lf 972875381953134642) (lf 6509830161)) (node (lf 1564859) (lf 1117002666804314176) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 93465736462348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 7453313349478921994260) (lf 13356032135)) (node (lf 11745452199) (lf 1008918477186793500) (lf 11745452199) (lf 11745452199)) (node (lf 113813212455051) (lf 9298167932724164952142) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 990900776048754758) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3424633) (lf 7453313358275015016484) (lf 12013723795)) (node (lf 134702859493557) (lf 14630469672) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 81370235961356) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969660047360073564168) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 1116994973108994106) (lf 9002983976757023670310) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 927841584031465526) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 860280998322323492) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054572732) (lf 1098953083654373384) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2751766533) (lf 9150404794865009737744) (lf 7748515317645549535288) (lf 2751766533)) (node (lf 1613893) (lf 16107044928) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 1004413779524010034) (lf 2007269) (lf 2007269)) (node (lf 3277077) (lf 945857082320945164) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1098989367538040844) (lf 1204357)) (node (lf 100617059360903) (lf 113259361976336) (lf 7453367414664683094076) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9298086864632337252424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 972882535221231672) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3227987) (lf 891794097328144404) (lf 1006739467)) (node (lf 100617462112403) (lf 12080021544) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028331806791) (lf 8855446081551400173658) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 7248535632) (lf 16846332147) (lf 16846332147))) (node (node (lf 712727) (lf 900809545336029200) (lf 9002893903664964468772) (lf 712727)) (node (lf 101717107957927) (lf 119858445107246) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 108858027065356) (lf 8120967257) (lf 8120967257)) (node (lf 136905641107641) (lf 747672310303211528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 188431) (lf 13825064995) (lf 972870983906623530) (lf 188431)) (node (lf 4094124061) (lf 131953610063926) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 972882533879054372) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 828752495148040204) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 7453223277486374420500) (lf 1409392645)) (node (lf 3959775243) (lf 112160655343644) (lf 1098981670956924988) (lf 3959775243)) (node (lf 48933166964805) (lf 1080977173957705806) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 1004423675799896124) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301739535) (lf 3318163) (lf 7453232293481722200100) (lf 5301739535)) (node (lf 33538661834773) (lf 109955995140136) (lf 33538661834773) (lf 33538661834773)) (node (lf 62128917192777) (lf 1004392885984198664) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104933028083) (lf 1098997064119607384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573015638220111880) (lf 10939269160) (lf 8117540260117842952228) (lf 10330573015638220111880)) (node (lf 35737953558569) (lf 7600959377255090946100) (lf 35737953558569) (lf 35737953558569)) (node (lf 104575551798932480008470554) (lf 134148203995148) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 7231952413996934955016) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 16107462768) (lf 7969840214434912895026) (lf 1564815)) (node (lf 139100906021021) (lf 119859250413626) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 909818389160312844) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 9002776801278559600660) (lf 4764803079)) (node (lf 7315365931) (lf 1008892084880932892) (lf 118754504278096) (lf 7315365931)) (node (lf 14564270277) (lf 1117024662674407536) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 1098986069003329604) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956873) (lf 3441009) (lf 9002776810074652622884) (lf 9731956873)) (node (lf 103916265447603) (lf 113263388508200) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410953375891) (lf 122604673957896) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 74772159496200) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 100066497396790) (lf 8117396146029278461990) (lf 12550627467)) (node (lf 12416630964) (lf 119858847760436) (lf 12416630964) (lf 12416630964)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 7305793433487435923464) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15100813457) (lf 900799095143464976) (lf 9002983983354093436978) (lf 15100813457)) (node (lf 11806492703664705601592) (lf 117661435084864) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1004421475568648234) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 882803388063301644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899020807) (lf 3293511) (lf 8117396136133673811988) (lf 4899020807)) (node (lf 16040452263) (lf 8265069172313467502620) (lf 16040452263) (lf 16040452263)) (node (lf 129207314800843) (lf 136353804124246) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186193) (lf 1098987168514957382) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161436819) (lf 3539321) (lf 8117396144929766834212) (lf 14161436819)) (node (lf 103915996881045) (lf 16912449576) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 122606552645644) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 6125057697579801018376) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230805) (lf 1335360) (lf 7748434245155675324458) (lf 121506572230805)) (node (lf 138001394393243) (lf 1135007169977516086) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890863261) (lf 1004400584444756004) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056879) (lf 9002983960264349253640) (lf 1056879) (lf 1056879))) (node (node (lf 125356406513826) (lf 9664200720) (lf 7969885253729721565240) (lf 125356406513826)) (node (lf 11953940559313576148996) (lf 1080987063388209216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 972882534818578482) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 1098979471933243404) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7248412684) (lf 1204359)) (node (lf 1035923583015338118) (lf 119856431841296) (lf 882808888305942588) (lf 1035923583015338118)) (node (lf 113812943986823) (lf 131954818023496) (lf 113812943986823) (lf 113812943986823)) (node (lf 16711999689) (lf 122607895412792) (lf 16711999689) (lf 16711999689))) (node (node (lf 5033517067) (lf 3408215) (lf 1098959680724140052) (lf 5033517067)) (node (lf 133603213631667) (lf 1080962874132037672) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 105012488036360) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 972892974609006674) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 963859940119330832) (lf 8117459195324550135844) (lf 12282159239)) (node (lf 135802102669479) (lf 138550143057966) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 6375997452) (lf 136904298930391) (lf 136904298930391)) (node (lf 16711884985) (lf 6789167505832317108232) (lf 16711884985) (lf 16711884985))) (node (node (lf 1319067) (lf 981897979403911246) (lf 1098971775352274986) (lf 1319067)) (node (lf 35738221977629) (lf 900822184887844922) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010280529) (lf 105014367191076) (lf 70925010280529) (lf 70925010280529)) (node (lf 2023615) (lf 909817289648668684) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 9002749779680795328532) (lf 4630683653)) (node (lf 129205167055019) (lf 918829991964557340) (lf 909834884116725828) (lf 129205167055019)) (node (lf 48933166964745) (lf 15034056800) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 891820484734795844) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 3473761) (lf 747687705345048612) (lf 11745239183)) (node (lf 64324987412501) (lf 117653516058664) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716473473078771784) (lf 860288693024784392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104933028021) (lf 134148204101727) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028833030733832) (lf 13691543592) (lf 6567806593440074252326) (lf 10330573028833030733832)) (node (lf 66524279136297) (lf 9298059832039456702516) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 860278798225293332) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 7969822176946659196936) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 1008923977362178134) (lf 7305793456577180106802) (lf 270365)) (node (lf 1135011022429913244) (lf 8855446063959214129210) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 843811) (lf 1004421475300212774) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 91266713174028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 7305712375291212873748) (lf 9597689991)) (node (lf 7315169293) (lf 7600959364060951412764) (lf 1098997064119713880) (lf 7315169293)) (node (lf 972888033719779464) (lf 123159127523406) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194347) (lf 108864469598278) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 3539313) (lf 7305712384087305895972) (lf 1812111379)) (node (lf 103915996995749) (lf 131955086458920) (lf 103915996995749) (lf 103915996995749)) (node (lf 1089988771729391762) (lf 972852292678778888) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 1098953083653816328) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 963870386754863158) (lf 882796793678037030) (lf 1286173)) (node (lf 16644513972) (lf 8265105214304626065460) (lf 16644513972) (lf 16644513972)) (node (lf 68725987057693) (lf 1004423673115541524) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 9002893888271801679880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 352291) (lf 1008885487810969616) (lf 7305757431078695960632) (lf 352291)) (node (lf 565315) (lf 138552156323904) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1098971775352168490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 972875381952888844) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 7305757411287486660628) (lf 40134926016521)) (node (lf 16174669969) (lf 131951865233436) (lf 16174669969) (lf 16174669969)) (node (lf 8634004080183119200394) (lf 136354072559706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723024) (lf 972888583004946506) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1946329093) (lf 3391869) (lf 7453331372673524531236) (lf 1946329093)) (node (lf 6936804533563976614036) (lf 1080987063388209192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 122606955347980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259286072) (lf 6936714436824497684488) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121508719763613) (lf 131952334995520) (lf 7748461266753439596586) (lf 121508719763613)) (node (lf 138001260044443) (lf 7896107283534492270646) (lf 138001260044443) (lf 138001260044443)) (node (lf 1008927827197264028) (lf 1004406082002976804) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007711) (lf 765693303332175884) (lf 1007711) (lf 1007711))) (node (node (lf 1368103) (lf 109960827043856) (lf 909828287046959160) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1135039055815114816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 97863783145522) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 103361341259788) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597579) (lf 3506473) (lf 1098997064119549964) (lf 1597579)) (node (lf 31338833174537) (lf 8265105194513416765456) (lf 9002902924058358759484) (lf 31338833174537)) (node (lf 118211393151111) (lf 8855401035659521736776) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081609) (lf 882808887433527356) (lf 16712081609) (lf 16712081609))) (node (node (lf 13624369291) (lf 3391835) (lf 990873289130475540) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 112162400288808) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998050958) (lf 115461539487826) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 122609640243282) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 89620667170844) (lf 8117477209723059650596) (lf 1543675913)) (node (lf 135801968320663) (lf 900818886352961588) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 118760074313740) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615675) (lf 765686710691774472) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 14362001443) (lf 7969822200036403380274) (lf 1826977)) (node (lf 68723839311901) (lf 1135009369000771642) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471083827036192) (lf 1099000915631702052) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 90167201529868) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 747678907372978196) (lf 13221568645)) (node (lf 1053944579064422562) (lf 100066027552796) (lf 1098986069003436100) (lf 1053944579064422562)) (node (lf 48933703852041) (lf 1008923977966157910) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772246187) (lf 122608700489796) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3162467) (lf 6936741473815424745508) (lf 11745222791)) (node (lf 31339638464533) (lf 138546787123240) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078722576) (lf 1004406080123928584) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9298276040563618513076) (lf 747672307484426248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107127827) (lf 136352529055784) (lf 765703203366191142) (lf 6107127827)) (node (lf 3825639465) (lf 1008918478797406260) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139035) (lf 1004403881905946644) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558077) (lf 7231970428395444469768) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270353) (lf 1117015863829921888) (lf 9002893911361545863218) (lf 270353)) (node (lf 532543) (lf 13422362688) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1098983323579875366) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 882798990016725004) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 9002812830075578630164) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 9298059818845317169180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12175328513094792527882) (lf 8265105228598277226574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 1004418178912763974) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3342709) (lf 9002812838871671652388) (lf 10134659219)) (node (lf 134702322573477) (lf 1080977167783411752) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 122604674187272) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 6789068426640514777096) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 112162669617210) (lf 972868784883367974) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 9298167918430513791028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846287716380) (lf 1098959680724262932) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975708) (lf 891787500258377736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1400995) (lf 7600869285471334072336) (lf 846777892263657528) (lf 1400995)) (node (lf 1614019) (lf 1117005965339246656) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 846774592856358962) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 882806686598234124) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499205) (lf 3342667) (lf 7969840197942238478356) (lf 110510650499205)) (node (lf 1966224) (lf 8265123215508996046876) (lf 1966224) (lf 1966224)) (node (lf 120960038027460) (lf 138553498501216) (lf 120960038027460) (lf 120960038027460)) (node (lf 1990771) (lf 1098989367538212938) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 3359103) (lf 8117414159328276348964) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 105015708942348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130777) (lf 738665111048454152) (lf 16712130777) (lf 16712130777))) (node (node (lf 990895282853224602) (lf 963880282359513160) (lf 7231970447087142141994) (lf 990895282853224602)) (node (lf 9224227824150619963546) (lf 1008918478931623990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232406172) (lf 891802892548751396) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 115457138689183988937637950) (lf 882786895388639244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239724199943) (lf 9150485859658302554128) (lf 101162318168120) (lf 30239724199943)) (node (lf 47834058006599) (lf 1008918480139583560) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 1099000916571226162) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3522845) (lf 972885277557686284) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p36667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dbe1f0936ea6670f94999532183be4c8297ac5ef25e907ce0ed81f2a547163c951418383c2060a955c3c925554a3e0ee928ea71f010c93d52ff81b20a2497f80faa71b05e4045538b82624e2645a87f191d21fc29c3c6070431085e3088216a70b192479d4803900606529c1c03707dd4e0607d930b07dd4dfe2e486be903723a440d537d80e63bd244dc8bb113520e64748838a6f74dd435453798d524dde1f7937590c623729b9c269013209029b8c7e911b909ce3ce827303654dbe0338611085102ee05f80bb00450fbe1eb83ee8027004c2e181f096c7160c3d9859a953b2d8c1a1833115392d8e5b18335155d135e1f284d6a6db076c3039277001608629b5c1bb070e04ec0b45369837a22f49b3c1690fff21643ff534783924d1a9b2c72906f5167e2c1859e87f300fc1fc53638c0e189a9b0c6590cae175a9afc8b511cf23a4473535d86920d1c19c8a9a92630d241a389309e9306ec5568ae9070e4d1a774cf491dd2058c0b28eba9dd33ba40af8ed2a6b7181c3114f499dc23b1c0b08f48a6b3016c9abc03b01014d56133823ea6a7175c31192db25914d46137867b04f54c262f89308a69f20ac42d534d8f061e2c3af44d78d3a135a9a5c58f0dc6106427e44d781de135a9a4caed00e6286a4bdc7b725924cc42eb493f927e0d0c4bd53478b061ecc2cd92d107a54d161f1863f0bad0df61e3837c96db00f402d808087f711f41fd4aa996da0d0c1988aa896db2af419a8b6ca68701141fd534181ca136299fd33126694cf601d81012677005c04053398b1e162c29053378542008c11a814f06fd4cd602d8218a66716342c784d2a663183c305879c85130764144532f87ca039426b532d8e520df2964c7b725914cae1f284d6a65300ec043532783ba181c10a532583960ebc2b9932286ff0f1c1bf5323828e05fa990c63f0142090a106c1d5009a083298fc6650cc2175a2d6c7bf0b594c762888c1c984b1424282850718494c6e98d812b024e3dea98dcfe9024a3e1298ccf17208e049c8bc5317878e1a3c3498380a62b00cc1f8c5dd07e1218e457886283e717c402281f28fd322bc3f453138cfa19ec3ce531186921aa2987c75d0d814c361eb8161254e4b14985c8650fd7212c3f55309808a07c2983c5c70b921cd2933c61124cd4c163c8878d0f16084419481a904e9127e2c580b9093d22de45b930391a6234433b53018f4e0f4297ac1db05ea4bd21f6c3d70bba0fb297fc82b0fc94bf696d87b50f394bee38087130f394be613a809b018611da415c8f110554bde3248c4ca5eb01040f952f38172034a978d2f10442087c85552f1a292087487152efa5de178c2ef923ea5df44342ed910ea5db03bc26d430b87860c2a3ecc7d910b94b3e1df92cea5d700b41f652e987c201840618428842f0774033826f042d4b9e2678c54a5cb163c9368023028606ca971c4b50952280a970c84d1047240441152df833a06bc06947f991f21fe296ec50f106d4b6e39287230bad4b660ee8216a4cf077493352d7843a44a296ac5e70e1a188a3b4c59101861da2969c58303924b3c2ce92d190aa22e645d88b8a59f07241ea52cd8e4205041af52cb878e1cc4964c6570f394b1e2c683c70e661e720c1c69d01de0a720c0c181032e060a962c2b701b203ea961c343066a2d92960c5fd00aa103a95fc09d0b9a172c2e382450296008a95ec07b10161f6647987d8a57717ac95cd207255b4ab47f452b78e521e7295ac7c510b54ace3a086aaa5630f5c1f848cb91c2232a957c7430d551f363e688db0d554ab612b90eca5571b9c08d832490eb21d4478885aa55300540068084803f007c00683f8a54f178401b83f0a54b036c07d52a38dce046c27d52a181f620343f3c8cd0fcd4a7e37d87050f394a7608786cf253704d494cc6f7252f1fd445d88eca52b1154044483787860434368830d0dee20dc48088e282131c9c2a441038bd607ba045c109001e040a044c08b00160222949c58b0b594a4637f87110f394a2e1f1928aa51f181c18a806304314a3694380fea51718fc0508476a5130f7c22783f8a50b1cc41bd4005800a000c942528781c2037c0d947698cce127a3b3c7670f021da2932c1e105c24992942c687051120662c8849e8fab1f5440c486f915e21ba941c66b0c494a06478887490cf0f7c1fd47c58f8a219a93fc3df0be20fea93dc3df24f522461728356907b1f5441e48698f9a2242417c7cd105d1f1e3e3886883db076c17481ec905b0f7c1fc4815902a23cc416527d91e6205293dc5ed07f549e601580271f3121f607181068fa31f4443e41f183b607c2409c8f1102549de0ed85eb03e149d67b98f9105ca3e3a0fac1db03e949c60ed9270a4e7039408352718bd607d2937c8b70fc3234c3f0526d822a0464011526b822e044c01152698e4e05242a4526780ce08625cdc58d08c6127a47ac83f120223d21e9c3bf07a51b1e05480c88d831b1c2e086c087170e2c5cd526581c61a4c14e5263989614146215261828a052423c4351861e0d428ccd25f2332498488182a72369497e92f82bd054a0ae486f526185560b048695199a332497e92f82b1058e434292fd0f3055a468a8ccd0e123320ad48f0525d895e129461643eb87ae0faa92dd25b24ba009c0158f72a4bb496c76c80311d75496e014802f006a3af292cc1c907a1) (ReplayFast.packedGroup 6 0x50fe3fe88448fff04ec38f87ff02d550f60d1854aa8771f744325439a7520fbaa1bc7750e994fee0e693faa86b4a1c082540d878e5032a19c03b25d6008aa18d2eb010150be99f859aa85b1fc442883c4a78b1c9c9e2542b80760412a14c5bf0b9e1b0aa13c5ef03dd509620b84a08ce7192433954238bce1b0aa10c1cd0ade4feaa0fc3d302d650763fe8854a7d34fa41f753b78f724edaa0dc82f0f954ff609d93fca833050c0a28022a7fb0e4c9fe5417821a04d2a0ac691265d504e0d9831b04e950463c1878b0ec9503e36f879ca81b1cb41be86978d2e1e72a05c65504c5502602081f4a80f215445c859ea80b1cc41bf53cf873e4f3aa01c79304e950062ab87a50b394ffe09d93fd8e3e0d829fdc7bf0b554fe62f6882ca7ef1e9c9fac3d327e71d349f8c8db109d4fbe4258530a76307249d853eda74619d29c4c59f271204d29efc7b127bd4fae3dc856d274d4fa64088864a4df49bc2cf53e787a24e7c09a53e5a4d60c9a9f1c57f0a954f8636a811109c94f7e9df88fda75619d23ffc74d0ffe23f29eec2571f854f6e0a0872106c14f667e28257232914ce0a08532a7af181c9eac05b25b106160c28360a7a7181c96c53d1821e04d29e7c7a707a54f360a4854aa797184421353c98346034a9e3c13d0aaa1c7429953c588c6152a9e1c4630ed14f060a987330a951dbe209849c8cf3104c250879309f919ce33c876f0ce54efe0dd93bd8f620f4a9ddc5650b554ee63f18854a76f15c49d053b58f660f4a9d9c03d03e94ec63d983d325a216729d7c7af0c9e4e8c33b53ad8bce189a9d5c85711ad4ea63e1885aa74f073c2d553a586860f329d1d39b0b3d4e860e685aaa73f1fd442a539d8c9e19da9cdc8b911a94e6632a8264a72f181c99a53958c0a189a9c3c86910c14de638e8530a6ab166c3a6933f91b622ca99bd26f01954c360e69292a603218c40252f9808249c2066c07301520332975c05700b206ca3e7c7cf10094b760ca88c6a5a7196c25052c98bc24de2962c8cd0b754ace0fc90a6a53b104c27e5259815e032a554c03d24e125ee0058017020d24fe3a585db0e9924c60ee897a9213078499b4273879609ca483c1dd270d24160ee933e92070f8c97c49018a124a7241bc339106d23fe2ed92b291f30efc96948f786724b72363c1b90d8d23ce39292c891e324c449f48e983ba4d521fdc3e307f523869ae8aa891a70efc98043f187ae0fc245dc3d725d522be01b930c87ab00dc96243c5877e0f52131c3c504c516762c1859c88130f64204440f87b2103a186c3c30619082e0ea820a840f0754103420983aa0822102c1d5040909961e2826484bf0f1412f445f87b6117a130c3c504c107ae0e981ea85170764145428783b20a1a451c3bf24b10f461df83d0879f0efc1e743cd877e0f3242cc03707d50fa61eb83e889930f74264440b87b2102a206c3d9081910461ec8410898b0f7426244c787ba131a297c5850a5d14ce2c2853290032164400485790b2215a423c859108d065645d81948ffb22ec3fe484b9176228a3f1c8bb0fc51fd645d87f48013212c004484990962122408c84b10211f7642587dc8fb7212c3ed4833909620ca3e7c8af0f9d22b645788ac912722bc44945ff91a617fa468c8d311a120a64698828903b234c40e483591d220d244cc8e9113121ce474887291b723e447b489f91f2227a420c8f91081208647c88209187240446147d392021f4a44ac901112922064808880907f240441f48cd919a236a455c8cd11552276466889c91532384454488791c2221a43cc8e110f122164798884917f23c445f47c391e21f0a445c8f111151dfe483877e9193240c3bf48c792121dfa462c9050efd230e47f877e8bff23242ff45bb918616ea460c8c10b7522fe45f85ba900f231c2dd4805918a16ea0cac8050329200640381948fa720040ca40098fa600223e7c7cf00111f2e3e580088f931f2400447c38f8600229c9c48908f10f06021886686c70f041b1435f87820d7a1b0c3c106c114c62c2853089c7161c27144e58b0e1392249c589092511761ed845c88c30f6c230445b87b6116a265c3dd0995166e2c1859aa6e7077c9b94b6383922d8a9b2c3c726c90fe61ef83f88213163408445ad8b1616b299ac1dd26694d0e1ef9342a68b077c9a2532d878e4cb29a0c3e526814e463d992cea5db1a7497652a787ae4a9a966c3c12599040e0ed8102a5830f6496052898bd24a22942c3c7250949a62b5926883db01040f64275879609d20f7c1db03dd08f60ef823c8483077c120423f83be08fa1fbc3df07ed0fd61ef83f488f70f8c23d447587c611d2239c3e308e512762c8849c8937164424d44a18b221282191c3c906450c9e1e4832686530f2419444d387ca134a1c0c3c707010dee1e3837a86f30f1c1bc421983ba086210ac1dd0429090e0ef82428533078414c429d83c20a7226dc3e509b513561f284d484270774109442787c2109a27fc58f09fd13f62c784fc89f7163c27d432187920c82192c3c906490a860f082a08537078414d429f83c20a7a122c1df048910a61f08428884b0f84212442187c21082211c3e1084511de1f1847688f30f8c23c44d987ca136227bc58f09ed13e62c784f88a9b16342a645498b1a15222a5c58d0a9549861f192608b53162c2d445a78b16169a2d5c58b0b55)) (q (ReplayFast.packedGroup 6 0xa242da867f0d16082c68c8049009a01546518d0d050a04a468f4285878e0f2c22584e7084e4cac2e3801b048908c617386c0840352ec67d822f19ea036415985e500720f5c65883c707920f2c1188d2d05ce2c6c58e8afd050a07e40f5880910220802118d4bb19f608bc67a94d901b20acc2f2803907ae32c41e383c907961a1c11881eb047a08fc046862d15fe120c5be4aff83aa07ec0fe87ce845f0364159823315fe33fc173822f1a592bfe658830515fd08ce65883c707920f2c58d8b1d04662bf2580c1bb283d08c61e3880f101a1fa446680fb1ac61aaa117c0d90bca00e41eb8cb103aa0f1c1e586871b4a07ac57f81fb03fa07e4580822f04621f3a119c2330bca00e41eb81d503f207fca704aff878e0f241e58b6104562bfaa8dc0dd2a3554763ae83b6aa371a2c2655517aa2e340aa8cc5e70d89545e6948cea9b4b36944074201996207541e383cb040207fc40387c30c5a02341224d2984aa34a2a8ac85711dd20ce1458833100d544e3d686f311de215c1e255118f5a0f12a87c39d148154362958b4e80a3075404a80510011542e0728100aa130f1c1dc55078b7e173c35e55038bce1af2a75c2070b6a0a22a5dd4eb297633aaa7bc7c30fc952eea5d950305ae34a4a7e94f71b7e341c67282a31a32340c957950591ba218c95355039a5a54061e383c90d260b7c14d54ff90260822a7ec3c707920b74a2354f7a9ee178468354f7a9d634b41e383c90d260a6c16f8ceaa9d753ac2f28d06a9d753ac67294f71a0e32c401c821b057e07ac40688cd1b7e0f2468c81291a3e53f4696868526ba1aa2a7ec3c90e162382a7dcae50a0a2ba2a7bccff078e0f241e58d2904aa092c6818cf5059e08f400d8298a55f1a1495754eb9a0e0f241e3944705a60a8c658803929d6237c40881eb043633faa75c03907920f1ca2382d3054653ac2e0867f0b9249946588d2d19fe086c35481eb0dd653daa7cc5c10b92189aa7bc80f10c60fbc2158626a9eb14ac2304d1399ea536468954f3801620b272bc4310876395aa78c70b0c411f6601683ef0fb201eaa77c86f100953b60bc8100a9d70f1c1e494e981c60a82a73c68729cb233435454ad8a6a134a542d4ad1509538e005801702094fa69f481eaa9b30f1c1e594a78c7e0284122489b9136231aa36d4a711fd498e931946d187d32c6a6c8cb08c6b18d422f54e18f8620240f5526389ba142493154df8a1e321aa6ec86910d9536e2f182b503d52896284850f143d28865108505144953661e483cb264d535e22383f8a9ab017404354d38bd20f02a68c4e7299f017421354cd812e18d423054cb889e18a26d2c8632561358e0ab8da4996332c46b154c98d221af2a51c44f251317a41fa4dbf878e0f246d6c0ef0d3a0a826d4c453007e0fda6d2c7370771368e02192889a6f17bc0f84cf1847e08f42df800d03e132c6a518cf105de34dc6d18da524ee00f40928cb099e333c46d68da89b77010493b4dad84b236ea6d1d4a305c60bac16882e91b5236fc6d18d3719e253249848daca993057c1eb83d50fce218498a8dbaa98f1a1c06c8335051220ac46c9310a98b013c20754c38bda0fe2a60c4e7089252fe3028426a97b1a2c06e84c8a973039408254b38bda52a622883f8a94f233440654a3a946358e6b18dbb04ae33c2a51d4272976368ca5c94a9079236fc97c8d372966528c58c8687051220ac46c86a9068e529aa5dc3c707920a6c14c85c1001e07d2a51d4a3056e368aa5cd4bb2972358aa5dc5d903dd52e62ef8dbaa96f114ca5854a987920d3ca5454b58d0e1aa2a59c3c70792035406c82991b4552a6a5494ad1b4952c62f483f8a95f1a449a054ad866a0cc454354ab87920d3aa54d4a31b460f24a548d63054e529aa54d4a31b460f24a548dbf0556529aa54d4a31b460f2497a8d370552529e1a78da4a94b00f42f781f4a9470f1c1e4829b0532511c2e08693001e34dc0fa8dbf0596358aa50c3c90796016c10944e38a12138aa4fc5c9084a134626884fe8d2f1a6c34b549d8e3e1d32a4dd06924020b2c87454998f7e4e9aa4bc1cf0b5952560d0854ca927026c2415491839605fa94cc6cf021e1eac0e192990261523e0a987330a9152363de8718a91702cc05a8022a7734ee41e254898dca0ca2a43c7a50aa21672a42c1cf2525520e36a8111061952062ab816a89c7043c36784e2a8ff17941f7462b82760e4c31547ff87261ffa315c62b27fd51f69358023051e0c92a3dcf3b28f3049c83854778aaa31faa3ac339021a1b4418652f7a5ee3122a29c50918d54c76471813b07261c7ca294c25984a4c746454c218a1a30823a7c6490e9d51ce08d84fea713070c9c45471838604d2610c5050a1e3082a37c5c70485050e0a1817aa8db143c931546b8a0a30caa34c0ed01d206caa33c50d183151960a383ab02f5518e1e3814703655096060865b284951860a484690a95517e62d84ab143551763d786490e3a15443a6545b8cce030c250545982e64a1aa2bc04302094ed60e4822b070a1c840a093b506c221044274263a5c2098aa2ac1c92769514e41f83608a671c842995451828e4cb2a1fc6930d8518aea1f816a8c5318a42de862aa89f01d409a544d8c7a090aa25c18b06c1512638e874ca88f038c14c5445823613f2a21c46b02a2152aa20c4630f021e142a581a31031) (q (ReplayFast.packedGroup 6 0x2b6c57484a915d55476a8e8a74ab3f17bc17881eeab3b099c1b293d50b8e08faacdc89511c5566615f81eaab2f0b9c1ab5595ab2a35bc1628de0ab2b0acc1578d769e3f1cdc2bd4d138a56344c78f5593801e20b2ac8c7610af1563e00d847a9cd3163c2c88e68ab1b10ac416558b807a07c2a86c82b03b222fc145862d2a19529617594a4ab130d34290558785d607caac2cb510a0a2d32ac1c85f1196192a9f4c03927d156063879338aaff55fc15382b91bc155fe70082ad1bb52d5e2878b56aafb0c3c14d4d1599ee553468a557b826255e69cf83d09cfb39f42958e9eaaef01040f855758036003408055738aaa55c62ab8c72aadf1a14354556d8546022a6eac25704923752ab5c2a302090e36246955a850b0e34142556985ca022aaa2c1572a89559e17a82ef0ec1551e0bc858b0b1a551aa04c2ef0be25022ab2c04124e30bbc938556383921ecc1e292d116c5558663b8c7d0aa629e2261c58b0b1e147a203c4c3080e1f0a937c4ab015e071c93780ca9cd336bc9b78e389b7336e49b78e68a7374e6c33a48c591ce2312aafd55f0b16163caacd55918dd557e2c5858f27fd2a8e55a83311545557639b8574aab701542fe840c98c3143c63055598a0a31f2aabc8791a31514e0e187ab0b364d7e9af86f6a7ff143ca29484782f20eea028c6870fd617841eb82b707aa036435586a9036e04f4344828b051215542988393021a22844528839108e2004a3a805127fd537e2c5858f0b1a1424a6f555586922402000c631111e21a443c886108c200041f847cd8f9a2182aa9c25d018a09e2aa8c5cf09b5553e2c5858d14f631e42a98c7eaa9b16342c8954b814218fc23d55498d260a7aaa3c75d0af1551639b8578aa870d941da55418b1e1634976553f86ca0ecaa9ec0e302094dc69b886aaaa771d94173875ea81702c4a0555398aa231a2967c7b3259e098e058865504c51f3e06d86850f9d54de98183c4aa6b1ec41e75303a606214a9f8d3f10e9554ce2c7858d0cfe1a1468e80e509b554c6187834e96af14245ab552f8b1e163406a80db01b2347467e869d09b554b62c7858d2a594cce3489332aa5b039426a48158d0e03641f7885b10ca218441587eb102954ae68e8cfd25db0f94976552985c607baa93c2cb03d5549602e8422aa470d1ca90c3c52a3f214447386f6aa3b29eca8bc55114e500162f088d911ba20ac431800507dd4fd63d3871d27e91a26344871f05154f2e03393caa65b0eb499652b78f6e4ada9e4d469265528960cb93c894432894510550d86b2090aa7ac055041150fe38b86269a1b181c6864f1f812653d2777c2491e3d344e2dc84ca931f181421247d18b9e090a200c045007e100478382571ee116ee1b293208807222c3f24401aa2e1a1406d943f007e0114012800f07ba10042e485f308063c142ed8d131dee263c3e884c9111e21a4445887911b223fc781847d1dfe3bf43188d190b7612340ea8efb0c223bba3e8c68507e600fc0228025001613743e888d911ba4a043f492a502c23c0c23e950c8fa3176c1f9803f008a1f42a86ceff1dfa3464245848d08463bea4c7c2a3056e3bcc14f836504a23bc23e8c4dd0d521bac28487d08807095c2f182cb03a6171c06d83f3007e009400683dd0982263c30086070c0a3c547af824900aa3c7c3e580931ec211f4a864401aa2e1a1406d943f07e617a401f8045004a003400583dd0982100c78281d30596178c12982491e963c7c31286270cf61bac7b2951d0d5211f446c8f611116024c26487c309ba109c7af849b091a1004603498f8d0a036c46688690d521324375850909ba148c7b647d18a463c02201d51f008a00942ed95171a2600fca1f82571dee0fcc006800b04a23bc4a90847d1dfe3bf4201887b1a32122c24684251df5100e77e80931dfe176c6898ef70d0a036c1ee882f10d2132426e84271df6123468c887f0fa2548c11e8769131e301c00484031009548e1ac83651de60adc1455521a87e0fcc2f4800d00161304a8ec4850c7e54749a2551f808a00942ed95171a2600fca1f82571dee0fcc2f48011001a002c1ef84c10c5a18cc31885d71de23bf423e951d848609041b6836504d61a7ca8686df084d545e021803f008a3b6412b8eeaaa1b4dcc12184a1291e11ea449c893106153ae1b28242a9c30b240af92a4a95714ac61a54738dc6175aa1fc5e907ea00fc022844f088a1304a3982571eda50fc7af547389823c0477d943f89be30cc27b84f90f061b6c0cc8c3b2526507e2878c36a55f18fc23c4da5811e06526b1c26725b134b600682409a5315d40a4857e9a4b0ad482c4d19812618c422f4d1385924abc0af88dd0fd24a92686c30f0431340e03c8bfa99ff13742914cfb89921aa426e86eb0a4533d635d876099cb027c050837e96371b9ca39480b85c250fa119ccfb04660a8c15394ab19fd08ce6948d0319460bcc67282331a250a0e93e880a84670f1c1e48b1b163a0a0c1194ce59a4a1e440d284590a9652bca868d1899470bcc1e381792a392d8629a934095ff203c43180390bca4ac240ac8cd05160f54142c3930d5508061008d06845f178c34381eb051220ac4044207845e20240f585b10b5e0a2440a8206845f204c41594ea8403545c67594bb196200e42f28cfb19ca0acc06c822f19ea080467f8305043607ac40488131056) (ReplayFast.packedGroup 6 0x57b6af689d093a7275c25189d2addf018421256ed8c720902b75c09d03655ba63af82f10ec95b9e2ea84d8a65b0a3499681a106495b96a338c7cadc7046cb548328adc3068c1c056df8a1e2f92b6ec57129315b6e47a949cadb30054212560d87560a4cb0656d78522045ab6ac6010c495b4e266869e838f071c255859eada315c4b67c3b10ec9547e07c83970261234e3d6839f2a3e234a098c1b707a2214442a87f10ffa04c2b66c33d16a95b2e0cc84fa92631e6c3c687990f264d8449881df03c25b1208bc3250646045c96c56c98f1a1e4c14b96c5ad8a0ca2b63c51b29095b160d08380ad87051c1d5828d06f95b060ee81e10645062e0db859b116a22cc3f887f90263062c09856bf8f1a1e141d88760ad7b0b5c3b056bb8c02188ab5cc6010c4156f633195bcad6f0a4c1be56b58ade4e9ab59c79b0f324a1c080557b867a0704abd56b185d61d829c5c10d03860cb49c5557b81f20e5cabd56af85ca1d82b56c4fb09ee046421256ab87ca0f8427b56a983c20f9434e85d6ad4f0a4419256a586665842b51c2b721b9050639081410a615a8693684fc8df31a4436146f58df21db437a568589fa5a1427b569f81320902b4ecbff0a22312ab4dc54d034213fab4cc10f27cd50bea17949ca79b15ac9e6569786ca08fab4ac5150b595a4e14692aaad23046c19455ed8b2657b2b47ca7701f22d4a9b4d3690b393496692912b20620adc86d4817902e53d2b46d44506a95a2e0cb8548ad1332042888c16ad0f155c1cf9612a7db12a40e193ecad0b045426c5683851a4cb2b40c6cf09c959263d7859ea0af415cb2452c5a58a1aaab3fc5630a9559f62828c6cacf700e49585679a50e04725edc4a517b559de36883390ded4fb63d793ecaaf3070407c83972af204cab3ac0eb036559ce368810d253559c62fe8410acdf04d494b86f2acdb046c193566b807207aab34c02b00623b52a7ac5fd29e9599e0cc84fcaccb066494956638a2220dab30c1bb073e234a297c52f113f227c427565facba3db47af842f1ea95976b2e9235086e48f2b2ec431087a4912b2dc4a91565596638b862899eb1154043418786ca0bf209bc78d0f0a33d2099c137030e04ca0c5c18b02d1323664a85051919595e1b283b8acab1eb49f356538a9e1222b28c9d913a6593e25489d6ac9b018c10c4aa795760cc4553564ba1c63bd421d90e8a7cf07049f35649a23640b415b90d680b3016427f564785c62aa2b22cc390c9230f2b21c5670ebd58feb1f9641ac8210fc21c8ef8ac83442421e8efeac7f3c04892843b221558c6b188c80ac7b054c1c0563b80ce4b625eecbdd09462fbab12c0632c4958e602687d8ac6f0704b1ad51f07a158ce5f3961318f558c62878c7aac5f01942778426ac5b0904b15c00d002a021ab14c05b00b20ca2b13c7ab0386143c2cf561ba1c6586c77a4817902e21bc9605625862a0862b11c42f2225587eb0f96231df210bc77d5623886e10f488256218a124f42b0fcf01221610c488a561d8a124b02b0dc43121c9586642d87c5081d585e1b582428a1706f4285538b81f24e2c2cf561587fe1392b09cb6325a2228a9afd46909b5142e285935f0b3d584636886f6ac1f113402e898eac1b051c1be48c5918a1bda467c8e7119d53dea7b80faac17072c0bd5609806e581e34392c8ac0b01742125603a642120ab00c68701b20a2aaffcabf074e28b2a63c0d92b59528600a824083730b0ca6340cd83720332119d4bb046508be15a822e8e9f1e8c3a75481837a5202482d4a11209240e1e58902937f06f44df5599806a566295bc3c7256d538601794e0abfb00cc95854778aa651daa33c50f28cd4e960df93a491ef1eac47b55f58bca57d2afdc39b277d134636f84d0a77707349dd54618ad251829e7c1bb279d50060de9400a78b159c9e2531587ae4c52451c7b3114557e601e9276abef02e496952698b1a49a2afac03907dd57ce1da95f1877657be0a38380abdb2b3c2558ad4abd7178421e83eeabd314d423c4107808205e41778106abcf119c05e849cabcb01742259328a88b1b9ca2255e38bce1c2c22a9362abc31804301879c9b531a4c16a86c29ac7181c6b14c0b8bd236a2508c56527f527ee5088c2313f612ac60555df839a16a2508ca110962129c6314a119446128c508523380ca108a7aecf5d087610d49194f5d9eba10b47a955dd834206640be549f802e0454a4f55db8c6e11eaaecc56909b1575e3048424abab01840d94a03940628242538c2c940712c42518a02aba7574c25884af1415574e50484b3189157465ed84a71785573e63f95cd8a1a306aae5c10502f94a860e580b50365472676791c59eca095c77f509181b24a82692cd2505660b2c8e44d259a4a425a82bd057056a0acc8485057a0ae0b2c8e242338466341aae4c697053d571e2c880b9036557160e08130ab8707741f0861125b526fe2a9859a911f22a444749b9937214144df55c1949a03e459155bf9e023c9c1568f46ab7b197c2eb55bb8ac2118ca2085ab032e066c2a595b98f1a206247cc7b311f156de34986bcab6b1e143c6875eab67072c97955b1837a05a245ec8bd10ae4e429a1c5f1268556be740954d1bb156b63438288ab570b2c15b8d6eab53137ca5e55a795ca140c57446bf8d261afa950c035254207aaad2c24b19ed568e2c585912b43)))) (q (q (ReplayFast.packedGroup 6 0x5af413d972105e21e4cbad8323261210ac15197492f865e149ae861d24ee4c7c012867f2f8a087c7aa92c91ee15f168ab92c922d15f0e7f68f3b22f645448f590712342482ca1cc02703ae024402683d701b21784a1c5749af82076c009975904f65c8417880b70cce5d6c984842b018a5ea479d915123d6482c0269748ad7b1e343c282df2d795f06be097bd84d609ea78acf1521e25ef47824f15af865ef410d8f14af873cec10e9150af835d6413d80b70cce5d6c77797b92f7a5ea606981b5039e5ea2bdec221043e42dabdcd7b921e15ea63c99725064e1e343c2864d2f0a1adcba787610a020e0cbd457b99fda09248bd52758f1a1e143b0838327b23b04bad9274aeaf095cbab56b18f1a1e1417196b0af67094412c90beaeb30cac21582a3018a1e343c2975b2f665214bd886b70ec209ec1c182e305ca09acbac92d72f7a49d4760d7b91d8149d693a825104ae049c8115275aeae049c93a5757843a5d5abded7bd2f7f3b4412b8f00af7b5ef4128913d2ea6432abdecfb52ea63e729ecd3d9219609447ce52d7af7a5eea8b0d16125ae3d92bdeceef2f7e5ef40939034af7f3edc10e8f9eaf7b0874124913eaf773db48b2821d22615d66333878d0f0a1d8417183832d7e293c21582a310ae5eec8e4975904a2095c8635759aeb23e62bddc6672b415ee612882571de15ede56a84a9159d215e981854f06561934575972710ae2ae2bdad195203a092489857b38e2e5ec6bad87932f6204dcb5d57b1ae4a0b3cbbc57afa7565cbabd6c1cf04f602dc0695785ae4a5e12b2dc63527792dee03c813491af2dec6004675adbe23e4ba84635a75619d204bc0970c69215e3d7867111aa235c45c88570b3a5cc4b2d57ab9fea43f41249182a7931e6c3cc93c8af532a9cb938ab327da2ae2bd3c9af132212a44d357a5987230dc2548c28927b24ec282893caf471e6c3c687990f264c4abd0cad9068e2ac2bcfc04d009e42b2bcec02d2c0d5e6e1808bbd05f15e66180830f05fd25be491899112de26bc4d39797895229a2bcac60b25b15e4e305826f25b15e463e2838caf1f00b496456e986aa5ba2bc6d151049644e2000c0012a353d265188f4915695d5610e9754af171a1c355578997ce5e1e5f284a917b15e1619388e0af071a14355578190ea117abbfcc152efb14145fe5753843a5d4abbdc6b70c4d5c6638b97190a3d5de61948354aeef040417f576ba8ce4aea8a6cf3721da08748a64bdb97b64d1cbb584a515b95dd635b8526adfb1adcb7e57738cce09eabb8c6bb0d664d82b9ec3872e795dbe4c484af13155db67b19125043a457abb3d7612ecd5dae57b934715755da61a18bbaaec35da4bb08efeaed3087c11090b0aecf452c874821d1e695d961aa82cf2d215d8ebb184a506862f2abb1c34317cd5d8610d8f0eaebf2bac2528aceaebb14342888af8aeb709bc13d4ec19d82092c75e5759aea65d5e1258fa29ddf3b547778f04aeab01344d953d984964f62ba9c04d2e995d469ff8c7cae9f1e143c9972aae9b177c4d952bda066049487649b380564af40f549a19366269c28189a0ae370784b8d571989fe4d04b8c9742ae9700dc96457498bc21f62ba3c5672e861a7426c57458d3a5c62ab3c78d0f0a559aba1c2f70eba0bf2ba0c5dd25dd5c1e3c996ab2e0e13dab90c78d0f0a1d8409b9720ae0f133498f56e9ae460bf2521ca4314920e3c5cb56d1ae0e5b42527c1c1149d54ee3c687852dd14c0e3c687852a7522de3d788b694d31ec498193be94c329a42528a60ae7f154c61a4a4387360e14521573d82762c022bbc1a10a3e15dc29c84fe96cf0ce45b3573b875a0dfa527c1c3149d5ce67fb918504924402b9bd017244e09348c946f58f5a1bd41e25735871e2e62b99d46909a95c260e083470d9e58d2b68d709183156c63c687852da12f763c986092d5a5bd25cac34717292f1609e85532b6120a65ed8bc310522f125edcbdd095e2f6ab98c7b107892dee2548bf88ceb1ec433a4b7396f612a45b94b9386622e4aa03d40727212ef60718100905312a45de4261861a20a413056dfadbe2fa2467c8cf0ce14b460e4859f8f66167c9689454ae5f1ec4338572d824e4182b95c6b70e315ca6231849cae4f1ec433893ab27795c960cc81a901a55c8eb8882a0ae431acc98f4b9586622e524efc9df09462772b8fc56d09115c4e2558bbc8deb545437a420b80aa082a96ec6cf25b95b6eb6d93fc90771eb4b894829905220ea4e1c1c1036e270ab8ec1c90b3d5c6eb888022ae3303bc26c57178ac61d7ab72ca0313e9599eb339292ace31b44199963493cf0154b3849e393ce0d1c19c89e293cf27cc19889e68a171eac251850aaba3065c2d54a138946284a4f8d5d113e1519ea3396e50a223052b8acf01086a4452b4dc78d0f265a6ab89c7a117e550be2ab942eae231e6c3cc80e72ce95c3e1c48a42991b3234287850919115c3605c849cae171eac3d68beeac6b1eb4b1a56378f5a58da8acc04f009a4562b2ed65d1ed95c262848c10ae0f141c2888c6eae0b18e412257039eba3d8c91c843124815c062a98c12adff511461056fd8bce5ae2b7dc01b053d5be63d7818aadeb18242104c258b7a5bd2610cc2118492dde087810d16ed5a86b5596a0949f06dc52756f797a62f442548bcaadeb16fc33456f38a9a15f2b78c5dd0fb1) (ReplayFast.packedGroup 6 0x4e09b82ed002601ac3cd878d0f321e143268501019e03442bb93eb2b624e9c2b186012bf219ec478827b2f7a1d843338383075a58ac86081550366042c19b86752ed25d8c40e46758cea29a452a8bd3094a2f2a534d7cb23fd295652a81bb2f5d19d65dd975918010cde5608ad72ebe28bc5348ab086670ccc33a833717a919d6197834517010cde19b8b648aef004c06880cf026e0bb43cd87992c565f4486086012bf219ec314862504f617042e186672bae15dc0d094330cea046c28f48f18d765dea45bc8b72c9115de3c687852eea1d7cb5f879b0f321e4c0d98bdb0aed19d62e086bb06020bf41d69722826f004c229801305da464c09b88e100fa1e4c33a96bd2f260c8a33ac79305da004c8c9813711c25b04478879b0f32180433a97ad00260bb48c9813711c201f4478844d288a01fc3c996c128fa4cb43c294850c365564241846726424f64b1893ff103a5f3c9814675ad764d4c32e96d6826f1e14bd6948500260bb48c9807f00fa1e4c93b8137019e034424484830a9e15cc1f197b12e865c44b8d974708ce028433d844d2d7613dc95d8c8d0ce904de17680130f0a5eb4a42807f00fa033c068979323261e4c33d96bb0b821aec95d92632cda04dc1d683b12d665ba2aacd7a106920d0c5ea53c984ae42f29cdc7ab0b354c0e5f8834315f148e60a49490a3271154ba750c1801e005c04342edaf460bb231ad3ff2ab114be7c6973885db5dcc176852f2df90bb6176852f0c0217a431242ed84f61e14009852f2f7a034405b866526060bb4b58832b2182521431486250dd60d342e085c50c6920769ee9193202e092489446358f1a1e143b096bf149e58ac1d695d700d61e6c3cc864d0f26207404396a1002e4bac0aa856727b25dfc31a967c903b003c005878d0f0a1d84b5f8a4f075a1e6c3cc864d27b2207408e81b302aa59f42b3977f0c6b49749ee8635179920769ec878d0f0a1d841c196bf0e6e1e4cb42856724724f7492e881ca4732fec92e923b085e490a860d6590a5f5dcc00984530f0a5eb4a42801300fe10ac98182ed2d620cac03587370546180496a844d24721bac30e80cf04f65ef429793dd2f6914be3c687850ec20e0cb5f8737054614bc40eca4f054625bc86095a1044e207442983cd2f11430612582571eee4ddc7e4496f92de095c12890c092df3efc1258f928a5f293c2a7864d273625bcbdb879309fa14bcb5081a108b2028a9cdd257247a4ddc84d52398f1a1e1430092d50ec20b3cbad97ad290a10ac981854f2d620cac39b82a30f265aecbb2939b06aa17642e0819903520c0c9e497bd191a19d492692512472471c3459748991b32349ec57d5844a3ef640d88509f1b3e347de57d38c6e11cabdad25324764ddc84a4f8d84b2093c12a8f8c9f7b5ecc7c8824b1f795ece12b97b2adc75b8c951525daf6a49742518c2eafa3004400c8086abaf0174aeb5751851a290a646cc8d2ea25f3e254850f18b519a630086688fe720743f957cd83824d72be3c413288931962848c64af6f5edcb3ed67d18f55c1e5f28a4d0aa62f8a297c667149e19343c984f7098225bcb8397b714ee2f9c63a83cd027a14babdbd35d2f0d5ed692e8c48af6300ecb5957af826a4e7c1e64a618c121254b0248a98ab222a442f4a5594c22952bd6c45500255ea61249180a7d317949f4575d979a0e6c53157598f624f9a9bbc5e1006e4ddc3565749800a1aaab9dd7b715ad5c86bae8ac4a7b34f64bda56afae925ee2176c78d0f0a0bb4b57539ba7360d52009c67b0025464e9ee9192a7370d343c687850f264e6c19482cf0ec15c660e792f2a7373d241aa460b8c1608529aed7af2e61451e8a38f2d043a4382566caaf068e2b3231ac6352e6116763d7939b0b3906d6576850f15d1004e0da801324eb18042f58624836b5eb40da4bdb8f0a1e3435b875f0f2649d20dac1b517b65d6cbde92d79e2a3b04be397572e912f6e0da827b0cce1e143c6935d0d6e1d7c2a7974f0a021d841c180132e322f6cbde93dd25ad5c66557934715914b5e0da827b016e199cbde975b2f525ee293ac5672e3106d60da935d0d6e1e343c2876125ae5ef438b82e5065649d296bd35d036a4c0c2a7832b00261c5c3c2948504f65ef433392d71d824f6421f93dca5af2b0c5658ac909524b5a9eed53b04964f72a9dcf9904a2431a9aec0130c514b5e55788f91591215e1298fc6836b1e343c2975b04f65ef433380b701a606d40e797b10d6e1d8417288570e2e4b5a42bc78d0f0a1adc3b0838310ad3d2616a832880274d74b9d801303b65d6413d972105e20ec41d680b72d7a1e4cbad83232a76153c3c680d32f0a073cba785190c3a49dc280931f001e1a7c26a856725863d22be0cab106622a7a9aed73b0026076cbac827b2e420bc405b86672f7a54ec2a796bd26ba1e343c980d3039e17ac93b9567263e003cba785190d3e140426a85672f825f2e7f2825122e95f06b7b9563186d0cce56c8ab106662a7ab9dd35d2eb203143c687850f262894bad827b2f7a5cec05b80d3039e072cbe097850d6e5d3c3af85010a9e3d24be397cb1de2094475e57cb84365f2612b8ebeaf8f087c11097c5a1465f0e1288f8aaf8310ac15197c11dea095c76257c1ae925d4c89c82511f4d5d2685e82511f1d4d76bde935caacf17acb5d535daf82076c00997592ace)) (q (ReplayFast.packedGroup 6 0x16f42c285871cd6366466e8ea9299e00e42738e9d0d0a4ac4670d387098912f600688668813102472784bd296e338225ec4bd1c3239fc0928d5e88b716242c2863108b523ae03d87db111112f64758ce1097a16242c1928311d633842048e4f097a16242c397e30812393c2f488eb19c212f473f8d5f0b0e34bc9b186271b8218149608e6e9a5f1c5c0938eae91d71024a5b8e4e881312f473f8d5f0b12161c2c18ea108123abc42c885b10c221743e2889d110a144c25b84b9024e3384bf280c50efa1dec3b886f1010223ac01e88d11a5e367412b86708813375c73f8d5f006e12f42c485870b063adc1f785af089211547378ce108124a0e697886b018e221c25c4eb79bae12f42c4858710b61f1422484552fcd3a8673f8d5f02523abc6eb8e7f1abe11540928ce09baf39fc6af8037097a16242c192831d5e3a842ec83ef10ca21744088885096e19ac2f58eb71b3a596470c9599043608846e08ce100b6358c1258dd6a50712f473f8d5f0b12160c42c885d110a12e409380c501123382750ce7f1abe12f49418ea1006e16242c183eb10b621743e28885096e19ac2c397db1cde139c60857db8b12161c20485f30c4952c6049845ca50700dc1f59387098d12f673f8d5f085612f47278037087610e42168ce11d5e39bc302805d299e139c75084c710d2218495885e51b3a223601e8086897b10ac73f8d5f2962338421a843f1cde3abc2f48605105a002c2138d2f09ce031c75084c70bd216242c1888d110a4a0c25e54b1885652c2b45c1610ab5131e2c2858701b6131aac6c45d2502229a73fd7db1c9e010c2f4958d2d1639fcbf688830b12160c25c97db1c9e52dcbee8ce0afc71114bf157ed8b121614940845d012634bab45d7db1c9e5a2c23e94d2ad175f6c72780432d1617a4433568b8b12160cbf6846318ae5f6c72780431b46169caef85a90f02542cb4557edafb6393c02185850b0e5facbf685a72bbe16a43c1950b033213ec63457edafb6368c72757eb8b0a160c63957e98f7e169abf3cce12fc739bcbf0c04f08155f7e2c485832fc55f6ebef8d9d2fc23384bed85890b0657d442e88852fba12e2bf0d7e100765f7c6ce85890b0657d442d885d0f8a221425c80c501025f962c48587009201742058e6eafc757d4bad84b8aeeb16242c19774afbf5f7c69757e1887210b475795e51cdd5f7ebef95f919c15f7e01985890b065f6c06384b9110a21741f68eb6afbb031c69757db887610fc7278da31d5d5f663458288adcb5b945ff84ab17f15f5e35786b52b795f2e1e486dd0f395ef60f2864921e15ede0df80732aa94abe28896768c230284957406780ce1842bdac6190c26175a82ad055186e12c42578a052bee30e282ad055187212cc50293a701721e1425050558f7e196c2d5819b094140ae81582cb056a4152308c61108495ec60398a00a89b1b8c27e50d586da5132815d02b056e4352bd6c5c70b7e189abd1c6970535205e26f88168d47306c59886a318315e8634c86950f395dee36f879d0d3213fabbad5f52eb612dabb9c2e302055d8e4fa807315815d7e25f975b910e217abacc68f0d1a1e72987c2e70e1a4c3a449c68701ba56b444984c8ae9f1ca41c05747873a0f4a9ccc0b1273138461cf8bc49c1f384470781b2ae8705a43fc884f0799501e3d881c9095e501a36cc6d90dae175ab91c7750e91032e0e280caae371b3c28486f6ae231ebc9ce570b8db65b5e209929d277306a425040cba772032ab40c10f0a125a02af5c6672bd61da2a27c1bf289d4e7e9cf97308edb1db41e254d98c2e187496d54d78f6a1d7a994c41328b519de3bc8676a4c357e40694233abee56cc11985731ba31224675c5e929ad08ce0e580b92bee56cc02e96d707c2196c40c85910f6e1814a678233265233ac2f386270db64a7c47992fd0e4e007423c4ceb83964984675817d1ba21d7a930d60b0ec23746392926099d71d540b8879d09ea06ca119d5f918161e44a6c8ceb04661d7c3b0817904025c2c12b8dd0ae1709241004233a9b206ac0d287970bce189c38586af09f65c2c2b5823302f95c2e86084d899d7359c67582511b2d08ce11982572dfb09246e856e98396034ab6bc0b92bee072c22680d289e713cc0328426ad8f1b6c27e56bf8bc20f543439370aaf30cf4abc56bd8bd220b2b59c5c70b9e136400b8424ad631084b7a96a78c1a1e72b3fd5e10c4159b62f8882cac7749a439394150ebd58360ee8274810b004400c8084abd74c8413a4423a8060ca2030c061084556c634884d2963b1724310438b87160e541c28b1c87170e2c591549fa93e2c7c1ce8b36a93f0e541d18bc880af021402b805d09415186210842700c22062a28c3450de9504e32784a50ced4f3630a861b25b54d4e30c861325b5098e1319454a65b1ef494948fd8f6223f41e753038c0a113431252998c0253c2694cd292c1615fa5fbc7af0f4a2fda41dc7ab1075270e0df89c2a3271ea4b854c8d8e4e59fa600c6e12d4d2f6e36f949e97a700b4af54b818f7a5b1a5b2c72d2c192b5e39393cc94ab1b9cb3648f18c2258ea268c11509a120ce3979460875f0ebca28440787b2101a33ac1d91065140e281929885db0f2ca0941378f1a1e1430088f10ec1016602e8058802704dc176879b0f1a1e643c980132e9e4c4c3144577abb60cde333865b04f5) (q (ReplayFast.packedGroup 6 0x285c2598c748e5f1fbc568472b8e561cbc2eb44eb89d6145c2808a730ac2158c2b28c3b0ef606245e68c3d14c60d1c46944eb8a2e162453984eb18b656ec61d44eb8a02145428b8c23010629cc9e0877b0b1206245c595bb17b22eac1a384eb2c6a01d41c48a0f27d631725c5c501175d1fe632d88188107140404187f917162e445d7c5150a2e2eba611cc190ef606243b89523177d2ebe052858918522fec61d8bcd20aa0d1c20e84eb0c4201d4a4c8a0497231fe46e94b8b88b61fe63fc846309de1fe4231858917162e4428b8c5a97232e443fc4b8b8ff22e2c5c8c58308c6162462b4b8b8ff2118c28085890a2a301c3f78ada8ff31fe4539c5010ef616140c4877118ee548c5f147ef80f21fba511c77b03121dc41a386f72a2a5cc2476c0b909411fe66bd85850b06145c639418d808620b2041c5850b0e020c0c68c690b12161c2c1856108c6317a3f7c34909d513be2c4858718a5131643484c48933161c2c18c3e831b020c22d41698c0a1082097c605299d020e05285850b02160c6c18c97010604bc0c6847308f2003404d849907ee326c27784a102d2168c62344ef8b0a16042c187850f1a196cb3f8517188d12662c285830a2a31ca0c6c0830b12161c2c1847d1a120634215844908aa38dc66080c7009e12e4443840a831b11f40418c9b192e360c1f180a50b1216142c08583093213bc4dd8c63191e308c68784b3144602e40c681cb01a2330429384351c6e15e424a841d25f913be28b86288933020c23e8c971b060f8c05285850932304c27786051c6e10d4660962b011257dc23d4499814a16242c2858318c6196c24c86130a4d12662c185851376175c64d85850b02160c57a86270e221c5c34b8e0325560cd45c8412f8106325c6c183e3014a10242c285810b06065c0d181a5013e11e423d847d1c9604bc0c6865b094213b420e84ef1376175c989872319261d0c24c81711c3d13be28b8626831b063428b96b90c421814250418d8b0a160c6478c230966288c97993032daa1282097cd090b0a160c28a8455198228942774083992e360c052812f0106068c04f847b0fde145428b818d192e1fbc28a85171b0604bc041809f08f6029420e86268fdf325cbf544eb8ef606240c88771253512662bc92fd0a4d04be64b85850b06168c6394083992e16242c28c55025e139c04181af0f361282041cc97025e13ac2c285810b0606ccae38499018231cc27385850b0214542d097a109b2003c0418c13085a10ec662412f992e161461a8c9f192e04ba277c0c714450636250865b2d7105a62778497036504be079854f0a021dec2c2818d031206443b8858318e6145428b856f0ada304c0458c7714e631e421d812f0fde1fd43fc88ed02d24abc37b839317160cacb498bae993f10242f08c9f098a21a443092a7256200cc6734c9f992e02942c2858318e6145428b8c13085a4e5472e4c998b12161462a4c979b0614d429d8d991c9e36742388e670a2a168428b856507c602942048581193238646878d1b004a00ec64b967f0cb61e7264bc5e1193e325c21d8d8a9a373864687926d020213fc07186051ca532661f180a50812160464c92a717f6261442d842d1a1e222c2628c9f1cba12543ce4c998b023264b3f89850cb6346a733c5831c9e30da6cecd9d1c9f16242c18e4e9ca71a7c2eb4d998b12160c6cc8e4f8ac2118c62b4e19802200840804dd7aede26026cccd991ba7160c61b4d998a7602942c085150b42145c1fa8c9b2bc2189a6c1cd9908de360c6e0c5890b06315a6cec58918513666bf58d838a2a145cbd64d7f84ce23c26bdc5850b0e31a26bac8ab0ab5221e443886a88bb160c22e4d6d889653426b4c2dd2a79356e2c485850b0e160c643841318c534ce3dc94849a371e74687c6df28e533b601e94d4814b17a40524cd1910a21da5b0c0170201235624b96ee8efb16142c185690ade308a2ecc17905b2022a2ddc00d010102960528d0e88bb116c5fd8515186d116e2c38c32832716242c294b0814b102466880a50bd6064c2ec88bb19ba32b401c83ec8327217444285d90b12160c6bd84b7018a064a052c40919a202942e085d90b12161c2dd804900ba0fa442d88610f8a4a0444588ab0816116c2628d1b1cba394c7338b6108b916ee0528d990b76216c1f68025010116ee6cc935708bb0294940845b0bd6176422e8d831a6635ec67685bb04b235d22ddd2a710ca1fac054825107aa35a42dd8d6c88bb3664bba81938cd609fa052cd9900d61df42c485850312064c3b88d7f2fbe57d4bba885b10ca4a043f587c51b3a4d5c6ad867111aa1f8c06486c7014a092412983d508ba374c7198dfb0b7639ea6cec5890b0e012402e840b1cd5366606285d91af5362e1f79387098b16142c38685098935fe2f58d989af716242c184b92eb60fa26afc05b1ac5223e2c285870d0a346c44784c49a5f43040804d1b8b0a160c2ac4d0f8bd6343a668c5eb19a2343e6bd8e4b04ae3422668c5eb085610ec21c842d1a5e33446c882571a4133462f585c10b7a343c6568cc50072338466884e7084e005c9954ce18b0a161c6704d0f8bd6346c6878d7e99c31a1467083f09a1f095c68745598e82156268dc5eb0b7a533c2738d5f1b1616f4a6784e704ae346a6afc5d90b0a161c34284c510d221849589315007233b2697c5eb0bb2) (ReplayFast.packedGroup 6 0x149a02bc08300ae02941f085c10d1e1a4434681911846104cbf584f5092e13ec40c865b2531064602b85850b06064463943e1814a015c2c1845d07c20f944d380852b7a2e2c23784630bae1b8c4c885a487cb020c2f380a508ba0f8402b85810b06269c1fc43e187ca0f8c1f08a7287f356f44da83f90e56175c2378819035e26ac3ce445d80ae5faa0c8c46300ae374a052c4ef00af126422e92930332066c33c80570b0a304cadd8bfa80af4a4c0cd85a5033a1cbc04185810966015cadd8987130a30e432d85e715ad015e0c8872f252610ac0cc80c5010616142c088d3186a196c2b680a50bce015c35e472f810616142c0845d252652140cc819b033a285c2f389128de7104c644445d8b0a140428a851708ba304c3f78c7688bb145c28a85010322153c04186a10ef61ddc3b893bb0ac6117452c8c1918361bcc1a48ac48de71bcc47288db074e1d2a22ec5172b7614043978c3a832316149d38191142e56ec50241918932169c28b85150a02020c350877b0b0a06240c88771198a56ec22e80830d421dec0c481910ee22f346608c3a998b2f8c6098c77198301d466044998b0a161c24c8c6899830d1cb374b7f82a61ccc1be44cd899a148a02bccad0db6020c27d84d9001e4fe432d805716fd32b636d8519253932961e28a0faa2a1bc24d5c78b09e2125a4c8c1af035216043ce899107c2107404185831312179c395499189fe150424d49158bda0fd22d2c663083a1282266c70b01050296bac86910d1a06ac27d40858bce020e507808501062644949819d033606642d285a70ac226ac0528581130e26142664913922a244c266c9b515ae1e4cade84cd09f52b5e395879d10321b7c23785d6941f02142d28083132232942d34991935602142d28083014a16243c187812d562b5c5078cad0b52065c0cc854b0a924d2c26689910bae11a46144cad8b4a021456b8ca58b12327a507c5a5010a2b5c2c48a0f193f15846144a0f8106021456b87bf0b1216a40e78c0718b212cc5074ad7810626ac56b8c9b8f0a1e0cb6b4ad7814a020c2d289ab0f065aac4da8085136f1efc3de8620936b17242e6841d07f126ae2c4858718a616940428499ab76116a204cad7011502166e080850b0e160c20489ab1b82020c2c38583093126ae6e085a5010602942c3858307ca26ac6e080850b0e160c20449ab98d613344d383f8893332246354409882631aa0a6c14d004502166e08583010a30521fcd5bd0936128423781a9289a175a042c4090b4a126426683e50106029404283f907ea20b423180112b7a126a1fcc3f91c8610b473143f9886610e471b40858812169424c84cd07ca02942c1841d010a11bc4d385d6810b020c052808507f220b402289ab087e34846c882571d5126ae6528cad04ae3372042c499083a102427885a507ca02944d58439136e287c40c80b90c4a326c2c080849357126420e840909e216941f28083014a16046508e430876335c50f881901721894042c6270f761e74042872a8933169404185870b06307424c8463135626d430294cf16fd26d62c38583183a169424c8463136a26ae2c38583135526d6052860529e6109a204c5a5081226d4231849896ff26dc721843b19ad26de21f8439198126d62d280a5136a15340d18a1f103126d62d285870b0610244da89b7014a1e343958605093513d60d081a92b721532204c5a50106322420487930f1a1254a4a84fa8813020c644841d07c2169405285830812269c39544098106322464f84f50b4a06a440c8463083a4a8c2c081ab0f3a029420487bb0c49102604180a5081206242c186210f6e31345e8969d16fe3aa43a196711895327e0418c89083a029464f44978346125c2a64c9f89f61b6c3134c8989f213dc0d4879309411696bf585a51af52c7699686db2d95169658e85a487a34fcc1e845a58106169427d819925261efc99684f7014a32642098c9e963b020c2c485850f061e4c949819b163a206462a4b1d810616943c19293033213e41f085a7261a1b8c36f8b1d014a322264bd41d07a132262c28c990afa26946444b1d8106169405287b9252606646bd8b1d09f61b6c3718c990826189a2d2cd7b01065fac2d285890b0a2c742098c54963b16242c28b1d0332066c27e87930942315258ed2930f061e1427e93b9193116962c28c352fd6325c04180a50b021694a429497039e1e243de9469163a13622d2d7eb010616142d285a70f7e234e4698c128b4b5fac04185a52526067464b80a50b0a16046098c99142e12cc662865b18e933161f297a10942206426984d9083a119401085d68b4b5fac64b80a50b021e143c487bd0b4a1efc64c94690942135464fc41d0c41325e041858503364a4c3df8c13193202e44694c8988ca175a611c49b093a1e4c5d7c1a909fd287e32d96d49357126cb86865b143e12cc64444eb893612743c6943c810713ac2c2858318e613ac2c4858318ae029404184eb175e160c4d5849b07c2269c5c549ab8cb61e34052808309d62ebc6118583134e30544d58c7b2b7a12cc2668c37143215340cb92f307f2120a611c5890b0a160c62b89a718e626ac2098b8b2d361334ade4baf89d613be2c3858318d513ae2758d7b09d6161c27795bb18652e463dc85632ba232325c5c49b1032139c20e81a30e561532539d69b09351fbe3f78ae691a7))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c6838dcd294e39dc3188d1f00664c54049885b10ca218494088cd08c2346424580dd1aa2080c15182b7059237bc715829b0b9e5a5a101c88b0c6232c40ea8ca1077a04fc6f78dbf1d2a1a1406d84c92f0614b420388bf0d521b3cb40873d0bee226a09fc82b03aa1a1c06c88bf0f86080cad640dd9962075465083bd04ae363c02094fd1bde1a1c45f85fd0bf617dc730960f19aa013400480dd027e342435486ab0f421ce43a093ef118d34262f582a303e9341e1288d1e99cf401c2168ffe99bb163ca074cdb8d2e0a8266bc83f0aae04ec9fe8393293a0944a404cc584da4b62660c0b92e4a19e233bc7a910a2214c47388d10cee1bda400c3c3021a2002652c1a106f9327e370832706520a441ab4c91843e1bda5ebc72d2d6d2ebe69a95ab1b3d2ea6128917c973308f404c96ea84bf0e44115871f04be209c41288391082512c18647998f1a1e643c295e125a92e2e28a862895eb5d1458d4ad78b9217043114a2385a60d5a4dac13313570704a16490981ba5f62117c0dd045d239622a83f88ef759e40d945c39f3e091c7e34497a87602aa1fcc1cd0b16577c94983f90f061e243bd85c311ca05bc4d5811b2bf20fe4aef88e5039a4edc99694970a9e15bc949877b0f06170c0bc858b0f1205bc4d581a9092e26d41aa811525d65aac3c08a230d7a0be4484827a944707349db9293292e577c2b7877b0f06170cb5583f911ca05e42c5878902de4bac4d581150352125c2a789b5179a5a143c287810b8a288c0118ce5093e583a4dacb65144626d4539cbd707222e62511c9b5136f0e741c28ba891cb0fe4aef856f039a4a4c3c1877b0b861e242a79497276e162c47281a102f60e0c4dad645179a30d461e81c127e92396b5584fb09fa017447280ed2dce50624d5c4fb135617549a049abad5613ec0d980e5291526460f1902b237e0acc84548d3823623822e1c8d3089a234c3bd81cd25261e243c295df0ade525c1fc932d276e162c2e1896f9866142461d45cb8b8e16fc31145c3922601f42e1941911da01ac2e580b30366042c13d899112de30a44d58bcd073a30f24d5d21d244a123491049918c2211cc13a85bf26b525be1c19559179a595461d45cb922601f42e1941908a657e4476842b08ea008caac85cb06aa044c47245cb9fd243b490391fb23d247bc8fa80930c62123423845c38b96170c31149138b9a171431148e5819e06ca469d497039a4cb431447ef83be58323bdc1cd292e4cb403f86288eef51144788a548e5f0f2c3df865d0f391c1e1e481132cea174e36e8324851f0a3c19045bb8bd2181422286268acb50640bd456392de462c8868249200113d602285f107ed06be0d78d791a0e095c72441af835e06741e5926104f1126638593ac892f4a1ca15445b90a2239c1a387ab2e35100e5318c3d0aae30da1f2c45b1b2a17ac24b8e471a4e00cc24c88650fd649dc0f780410546355c1f28403014e03ea24cc4971c8e1264693449788b64c246ca409183ae02443e1440385460f5c22d8d9507ca125c75a85e108064a9c42d886510c220ac3f588cd01f61aa40af8e2f05ae0b8c6fa8e13067256b224bc3e50546116c6ca82df05e237d471781d902be03ec3f287c3092e57e466d44cd808a59b2265c58f0b2211140b444b5802a16ea259c4b515b9126698a8eb2892f163c2c8804d009e36e2238d7812be91176227936288b73acc12b8d2687cb036c06c83e488071a1c34283e59bea550474d41898f4e1924b9188fc82a3036c34284ca814b07342d640838db613da02bc151014a015c2c4858707ca015c2c48bd9014a0544201851700ae162462d81510a02020c3508189068e1bd2201c4cd02a10f9628a8c5282a3015c2c4858518aa020c2f380570b12161c0a883e518a50fe62b295de87cb020c34686910d1e029402b858909f6068464f854882a302940a887b90ac6169a0a8c5890106015c05286bd0f7a327c2d3414d82a205321f0c82d0016263a052c0571b81021616f837c80af02141f080570f06100cb558c9b07f20f9405287850b0626d422e845b1bae175c23788190172574c5ff445b80ae029422d808288bb015c1f280a50f121e143c080830b0251043ab929f0d79116e3dd87b70d79100e1fc84ee87c30fe41f280570f0a1e0404187070806118c24d83e109ce1482201c08300ae1c1c28083f9014a160c62580850d7a1edc5e88a2318910f9602b83e50b061614201845b17da0d1457a445b88b6100c2c2858317da020c350877b03121dc4652445b80ae0f963dc84030dd602941f2808288070fe402b87890f0a1e0404185850b02160c94f8c9087f3029402b80830f7a1ee41f2c0850d7903f60e785a8814b02946bd805701fa1efc3de80830d2217042e487850f060644209862081fb5fac052c0fd00ae1e043c280830d220f8423180a50a9206840d184a10f06161c2c18c3f09f6104c383852681fb015c3c0878501061a441f08463014a15240d184a10f7a1efc22d84130b92170431040a5814a03f427743e18936125c40c40fdab76116c052c05701061a442ea85d30b8217243c287810f0606442098497103211c423180a509f649b44db80830eae1e243c287810b0215fc94f8157004a1a44349867f0b0e1b04a3382a301fa37c474b8d5301b2132420180fa814b1c1c2d080a483232ebc25040a58826) (ReplayFast.packedGroup 6 0x2504a168989130612a44c5492192ea14144b847ef8c9a46fa390d0db21d20aa4818444784fe111c39089af128225944908927128202dc3f7864d294e50b4324897d133a2704bcb8928924f250405b892692cb0e0c4b94921816e25944908973aa4615a491c4965a5360ee4493c1cb0ad2034c491d4b7091124860ed81df2e7123f6b9793ab2a691c862238567128202dc3f7801325361e343c287650766072c0a48720888f2504a53942d03b6077c223896d12ee25d4254881c888f250405b87ef0f1a52ec49085fb0396034c2e28011088e153ca5484888e43008400895ca8bf707840ef95ee888f250405b87ef0c9a52ec49185fb088e0724b934447928202dc3f7864d2976248449185fb294e26ec4b18721088e27040e093f6888f529c4a0942d133202dc0e580d3003a174423d87ef0c9a076c00985731296122419d81e511fa447c252848d1302111c88b45fba94e2504a16838329a253542fd838512c517ee0e485fa92472504491838329a22592491d4a7137a2504a1697a7276124864a080b70fde1934a918973124624844d781bb128202dc3f7864d2e4d2486a538941285a2484492892709524ec2491d4a7124525cea538941285a25b44bb891f12e625d42548553037a1672491c9a71246154c4d254bb803a17444a0942d08f6120c24280b70fde529c0ed81df2a6e034c0e594bb0af2004c1d98f8caa6f171400894a988a620b2a53c941285a171400e85d1130a529c0e780b70fde1e149d392930ac211ec06994a90905548e1c194d1123a247c1c7895c923b0e141cd891caa13076c0ef8eeeaa03335429154bb83c2077c0cb819b29760e02a7ec97d07222572a6ac38512c125964bb838512c953460f081df06f20dec0d194bb8f1a1fbaa53c9851282529c13f54b18ac211eaa53d42d0b8a00742e881dd03be004432e87bf04ea066c2d5856108f6529c4168482a94f00742e887bf0b56158423d9293292b113c24154818032004404054738b8a173431354719f4e3e3c10e8ec4a89706a413a543d84365ee2a1dc1db03be2072a16c0c30cce1fbaa0ed29b0771505e0e4965aa81f5ea47f94e618f46398294dc15325354fd63308274a73706f42ab939a91030f7c9a9931289270ffc440889509261de4b0a4295852a0e029f9c7ab2c214fc627393ca800b1a1c00286a8a7df17840dc53c1839212a49dcc64f237d4e7eb8d959b2d014e5628896a49d671414759538984ce09ea9b4d2b507dd4cfe3d393f1079d48c6b818f4f9e9e48c421c842f1eb14cde2ab88f8a53b0f7c39687312f693d3e9188f4f08663d42918c437087e10f4918529b83c2077c3998380a533155c3a652838a4e5112910c1c1079946fe3d89536a2fb28940bd510f83824e7cae2510da1ca439c24690e8a0ab17841f747e18fc2415284ed78d214d415642983cc917b1ecc45e502b8c3e021a2cfc1c9095e167a0e3c0af09564cdc0e34eef9d823bba7e3c6dd064d3ade3d2859a930f358c19043df87be261a75ac8e72ced0f8e0e0973087bf0f7c1f1848296c71e941ce8b63267e51225e2c0f9178922f645e971c9d67043cae24eaf867e0d245aa4ead868a5a1a065c7a701953aa63c192929d4f1e9c1e74ea589f21e0cb324ea1834e1e7274ec25721f93a6e2f2966a9d2f1b741914e95885a123469088751a3139fe0a38378994b0a3419183210f16329273dc2b5259139de3c587810e3139be3da972a841717f410545fb89521672296c5fb0a5939ae18b82189ccf01cc0df87a12aa9398e28293889cc31924a4e4e5d8cb6126a729c28d0ba5393e36e83230c0e045a725c18706013926aec817c9c8f003c006817102a9390e72182c70a59390e721903705624092721c2af0592437a71bc79d0a82231a717c5110a1e2cca715c3932db53866bad84ba9c270a341ab4e0389522b0a6fac1bd0aa64da26f8c36f0e6937be30686db299d375e2518b5c932340ac4c84dd3839e4cb254dc33d065a2a6a6e6c50f021a0ce4a384dc186822a1a6dfc6e72dc536e634886c49b3b427481982b520b5366616082b92459365653b8be718f65a1c6414d918a6a15e26c7c63f0905362e56f84ab15ed360e66a80ef81de4a8a6bdc7bd261935e608a8d1e9aaf1a4426c4d538d5e1ad42eb4d5195aa143c56c4d278c1a1b6c2144d2180660fba68fc6db09f5346e3dc856d0b4d342605c87f890e74aec3114441895e592445a88730881341e3de851729091106257844099ab1b9cb4849919322443a651c5352e89328620988ec9753482c5d48fee947b186436c4a37814218fc12048c7af42136244dc6910f2314d426c45fb856a0b1c16590528a5b14b415982c5236914b684182ad20bd1186057858910a221543f887e3032a04b40ac80c8880f04ec1c9816a877b196c20f84a0840716fc2e786c483ff0cc4a0b40018002347a06ec5ed08560fd2000cea703fe000498481ae80033a9c1f380dd1d5a00046f79501297607fe12b8d8e800300046838dcc8003000471582591a3d00061e583c7294e39dc06e8ead0bba0f9c1eb8cb103aa0f2468f8033012600046a880d9040654243ae84871d4a058451b8a3d2bfa07fc9d4420381ba3ab41e583c7294e347c000819d034a05f43ae8257076a0bc46c740019cee03747568791034a328c2a58ea5295e3a54295800081bb17741eb83c70792)) (q (ReplayFast.packedGroup 6 0x3c544a781df2a12263410f97c4816308cc223825d10ae07840ed81df04f602c41d983bb27b25d3c0c28a248467215c223825d0546249c13d8279016208cc173826303f2253442b844703c2076c2e285cd03be24849ec835904561c5c1dc90cd2176433c31387370bb61a1c215844f2e92158a4a6c501129a525c1aa89590c3e14344a8492190ae0e0c0f081db03ba077c9ec81850e2e5c94512835506521b243c58381124125362809497121d098e49381db03ba077c85197c3216d08ce493844703b607740ef8233214e428c11589970686098a119c92704662534131834313192536223825d03c207742e681df12a908ce22381f904ba09e449381e103ba253466a832104665c92490c95d084a259a119c44704ba09e413d8185046624824a6c44703b6077c131894d04560d0c85e4927888e09744938278929f076c0ee81df1e2a092c4a7821d04425e324a7c1dd03be3c5c10d8f08924f111c12e8995129e266ca848927046609ea4cdc01903ba077c008894f2a12021c4ce899b0496095c7dd821b1f45266e0ed81df287a266a4cec1dd03c23354223825d06aa187c13d499b83ba077c498494f83ba077c4a7499583ba077c0c29509129f0874bab8931a27e09247db4927888e097413d892190ae0e0c223801903b617340ef892727b2243c490893103f20cbc4a783cd06aa2144426861f1072208c2139483273257dc4ca45fb888e09742fd827892af0cd419f89429263255c28289588bf7111c12e893104f617ec1ab493187be111c12e885704f617540f085c503ba0d3c1ab83b307761b744988329035a4ada4ccc1c12f5d265e223825d03c207742e681df1d2e0c8408b81a10f160e041a48966931b076c0ef96ae92ab0c8408b81a10f160e024a7c44703b607740ef81f9065e4272131c44703b607740ef894f03f20cd484e40b1816250842fd80110032098c043844703c2076c0ee81df131a4f644d08cd506aa23844aa81f92139263600e85d108961144afb826584ca120a058c5fb002200641318087016211540ed81df27b2143c4c6498b99aa0d524c4c03307d517ee1318011003240aa19dc1a51d41098e131943b067602c20dec1bd0bf5260e1c88e6093030e74753497f8bba3a523cdc3831c851e663cd879892fb280cb7249798a325c2a14ac14b052925de1a68e5292eb1eccb8e43bd81820ef24b6c5e12bf91cbe2c5872e851f044c147496b8a2e2c724b4c7b317ed015e02b8d4a92c7015c71e496180ae33324afc0571d15256e02b8e0a92a7015c6c3494780ae345a4a2c0571d1d24a602b8e72923b015c741491980ae3a42412c0571cb11dae02b8e8681770f7c12e8447017501462c280508bf71e94a174425868e58da1e9c33d2a3d0ebe32793ec867717142e6862703ba078419d87171d2e076c0ef95091e2a5d5c03c844703b6077454e92b312a10cee2e285cd0c4e00640ed81df2b665c9421296c727b2542421f850512fd098e30f80b110ae0e0c131833b28aa21344118593088e07840ed81dd03be56cc9ec850f133626e49cc8cd503f2256a19dc61f03b6077c4bc850f27b1098e131896b089257dc227801d0ba25254132c4890ad211ea131c50110ae0e0c9a3854f089e12244c240b1816250844c24233a92e061600c801119e902c60e580b110ae111c0f081dd138225d40c28851109a206c41182331332502c9cc822b03f2258c4ac85fb07561e2c4a5832906760794b92806b044d08ce00c80112bee4bcc2268086830b215c1c187a707a502c622381850456246c11996dd03c20ebc42b8383088e07744ae896312c21954058826503f2253466a81e1075e08cc2ea8021003a17444af8573123a12120c2c44704ba09e442b81e1075e5b7411983b104c6061422381db03ba077c0f290a303f224620c2c8570706111c4b1897513320ceca0588251046210442683d3079a1dac0c249198466072c3db85d503c2008400c81db003a17440ee85cd03be24644a7896d19aa10a4861881d091a431448ec91d08f524660f083af10ae0e0c22385d500420774a2a884d1046502c4b0898312a64ed42b98cd5132e49a40a4963b1c91098e42b8383088e252c4a28263128d215e42b8918923b4cac93448579236247449480190022215c4b485732922021c512496983b6077c7c6892903c24d94223897712bd215e2238969125207840ef936512be08ac42b4969923a24a448d857329222894229848890af076c0ef8f8d10ad24ee05c8818923f07840ee810d021e24b466a893a923b25a448f891d123125de1158856923b07840ef892926ca24724b4c92903c2077c9b281db1f1a25a422381df04560e3c8c2497380ae37224b8c0571bd10996a2a92e104c925a64ae891d1231215e0ed81df10ae4332494c919125207840ef839d074e53f473f891e925307840ef897d12320e141cd89691cfe24a24a0c0571c49249e0e081c312e9246e223825d04f10f4e0e083d291ef07e447b491983b6077c2974917843e42ca488ccd50a41243e0f081dd19aa24341a689a0921b07840ee8cd51d2e2682223c4471271242e062827e888f50ec4a0844704ee529ca16892712322444251890f0c3e09dc486891b068a4e4442888e70f6607840ee971b0a1e245cb528cd51215249e49380732a112596ba783b2924f111c4a082772901111e223943b294e) (q (ReplayFast.packedGroup 6 0xaf49c68d769a7b0a941608eb904ae34c2152cbaf02fe0f9419582a3035a1e5415283250d2634f4079937b0eba546269ec17f07ca34f469a95471aee366c12c8cee9a7b163c2c8832b0f2a06b4152832726de0c9434982a3057254640bf83e52666163c3ae8e2d1c4638a426f8ae4854b34f41528dd9272e4d9489f8d54a6cb34f41528dd9272e0cac15f911f1b25376669c82bf1ac934f619582a302fe0f946ec937b213a1d749d482bf054e4d9469e53a9865637649bd817f07ca42743ae82a31a6a0aa46b793658d26546284ed09d1b3e0b0c69a509d857e0b046b04dd986561e540d681f7064e0a8c1529365213a0b0415c8dff1c6a511c1b28eb90496376284ec2a526ca0a8c6cf8d6f057a511c6bb83652139499638c955e854b0cac0bf83e524ca551cabf8d6f054a35da689d2811116344a9ccd2a710b620ac34394c70bc24a9c430833929c94dee9bd93991a7e0ae46a15399857e0b14700537b9ae634d415d8d76a6f349b42c5858f024a149422a8cc6a6cf17841828004a6c3163c2c89360a6cb0aac1538d9ea6c31814214535389be4acca6e94bc955f0cfc19e8aae967706c40d6819f034e2cea07fc03b01fd4a6e94d8e35055a37fa98fc6070c49333e21b8433199d4c46aa8847aa5fb163c2c88168a5cb3a7c9598e6ca5c31c34acb52db9b56087465f4cd99a7208746544cd3806e03ec98583ea996733646598cd32567137c96049278b16163c49381b4a5370ad41638de0a533115494c4d4f8b1a163c75b92ed1e12353a60ec4df18394a662c5858f0e2e1492936c58f0b2211240b4526b8bc60ad4bc54fa38d0a1a1c7d18d8ca4d318c43198d852a9a35aa91cc6871d0542ee2c7858d1bce4bb473a4dfd8b1e16346fe92ed1d3d3e8eaa08d6e94bf0adcb5f4a499492297a5a7c6351b252cee7078cd9024a355257fcaff1d3528ee97a8d7282ff2cec85d8b4f0a9e1e3c0d881ad0f0e067c0d385ed218a05fca5b91bf19b235540928e0f0e1a561c6d48fa314760b9c3b251bf8b16163c31a870d223e34fc89fc12b1951447e09381291971445e2c5858f2b4e2bb20bfd0bb169e05fc2a7878f0f0e022c1798764a18b113c2614b3baca62cea85dc7870f1e153c3af8b4f82fe553c0bf858b0b1a2d3ca8b8a74969f162c2c69572947705fc2c5858d16a22d3c2a98a3a82ff153c0cf81a702fe05f2828c4ab17b114ae2f0937b2cf505fe0bf87870b16163c3ca95650a560a8c17282f320a242ec38c86351b26095c75550bb9676153c6d18488a0a3162c2c78cef1a6254cc8288da30a42147c68586eb085600e496450518f0e162c2c787951a461c6431a4e7da672348a295c17f2aca54b42958e7ca057003400d81049d4f034c13f4e7d82fe559473e858d169e2cec2a78ae703ca12246c48da30b2a364a73ec58b0b1a31cca96852a9a2b1c5c2904c4d8e2e0d5a0bfc54f033e069c0bf4baf8b16163c38585208a5714ac5d7954d1baa366c623c2511ad52ebe73e8257175d14ae6958cef1a3a092c2958d14975f36142958d8c96773a9c59d8c4720552cee59d8c4d02062ebc82890a3aa9a42766cd8d6b04a233ba5d7c58f0b1a54b4aa095b1175d40ae2c5858d205630da828c58d1b1a52ac6c24c4d83ca2b42623c54f0f1e1e1cb674a67989a311c2aa8a66a05730f42a88c349f4737cc1598d929e133a8c1658d8c9d6f3adc6b08d35056a34f275bd5ab1bfe0acc6cf4ea78b1a3a9c754d73f14c5378e34286871c8255046f14ea78b1630da331c7930f0a198c32f8ea18d721c6274ac34511f92926b878a488f471e8c1d3864925313a461c496129d1f14142548c52810b0bc404246b98d721ac42eb4e8b83821eb4b394c659b7e317e4789444981b303462f861f18c314146304c5f8a0a3022606cc5f181a187c6324e8781b61322741c5e10e821f341f84cf599ea045427c46bf8bce1c3435f4e7f8a0216b2739c24b2041398e16590509cc31c9cb214e5990964f1a729c6db0e31390e12891349c7b1424b4c4e258f7a206424d819b2526146c28b84268213042423d4937816224da6c3c1c10c925c9a0a4c5690292361a032c0652ba9382e30e86170bad37a60a98733291e135c1be4dc9937205f26c3c1cb02f9354e88182b721a5352e0608022914b04f41cf93791a96229409493669a9704f49bc889f2cc1345e478876900cd343e256964e99eb13dca2286df05393336a77840c97ef3db491e843b249d2d5e058892e9163230c4588eb6963b1784a8286a8947b010ca5c4a038c0e07742f38705253e5d6431e85d68c131824b5343df87be354a4e0c3df14791cae1ef872a937b0f7c687414d87be05322b2c3df0ac926e61ef9418935f0f7ca6c49a787be4d4a36cc3df0db126961ef93e493430f7cbeb499d87be4f324cdc3df2f69265e1ef9770932b0f7cade498d87be522a4b3c3df28f925761ef931e92b30f7ca19495787be4d824aac3df25f925461ef92e4929f0f7c96d494d87be49aa4a1c3df24d9008e1ef80228baf0f7c2eb492783ca2d5c5aa4921821e1ecc73145fb8d3214dc26d45cd8586233498840118042004408245c588c624ea131c4490c4908ce1eb8d2100664ea2058c91b0162140411985fb088e09740f085cd04c603442e281171d5224322e2c44703ba077c4ab898d03ca5e340fc894284c708cc2fd81db03ba) (ReplayFast.packedGroup 6 0xc945c443dd854a2ebc72283dd0e1a04a470243dd854a2ebcaaf8e44854b52dc0d34205871a1234aab886a834f069c65381a7040a095c66f41a7834e10ac26183dc834f069c102822100924fa43c78e3f040a069c110804927d21e3c1528e510bc621bc0638d0a90df01244d99755009e39a23c7d0c507bb08141ee8795034e0cac3c39265054b0a941028baf07b908160d38205195e1e3c0958d928f1f081465781a7024a4ce43758205195e012469a926d0e16368c6c08d9f1afa3e8c218978e834f069c51d878f040a33323c7c2a50b16163c31a8cbf0f1e21ba65fc42b25fa333c6634cb9871e1a2c1454cb3827a37d2654c4570c0a188a152c2a50f1e557a5e0ce292a8237825a7c0490b16163cac242a5854a21ba59dc505178121be2c5858f0fab3054264c50518210a962158437087e4bf472d41a7836206b40cf81a719720a9421584c31c1e10dc97e8e06854b067c0d687d50362069c26484c3054913260cf81ad0faa01240d8858f034e163488f8e0f089e38145d78e1b26721bac26447d5840a35cc65c81b1035a162c2c7819f034e34fc3ea8e0f0a4234fca968e0d00560124375870b24da368c70d8e071c0a1a1421892c88fab05fc1f282051ae61e1c2c5858f0f2a140431a87192a8e38041298d00845b12ac5594205840a162c2c7822d1b76148431a8b3a845b081411687950f0e1c642c5858f0a3e1e3e30f81b1033e3a9a2f7c00f24ed1326ba5867f0d0a134c70642a5a23e383a116cbaf045a081497a8b3a845b4bd48df420985c60eea102c10305c60bac0f6817f07ca1e3c3c3858b033e069c2c6817b2b2107d6aa08dc481ff0f5c1ec8e3880930a941029773169e03fc6668d89009232bc0938d34809336240248ccd01fe162c2c7859103ea08249b792fd10de18d430f95a3024e3362104ccbf1a8e0b2c7384049997e0814151817f07ca01249c68d4e8093333407f8ccf009107d665f8ce3059632a2024c205054605fc1f2938d0412333495985ef01fe13243ea84df197e0a9475b8cb310de07d4246840b0092013c11641f5854a05fc1f2858d0b2207d41658d391a92345468641f5997e05fc1f2858d0b2207d47408d15802a11f423a4cb3997e39441658d4490df34546a647d589be0ff42c783e7085e115c608422d9a1a32ca0faccbf054a07d46ff8d0d1b85082610282a302fe0f949c68ccd099203fc65f8eb7041235840938ce28413081415282a30596178c3428ca9041254c469c4209809e21c43ea886f03a60f642fe821d100a0824316825d045a5a5c69d44c9999a17bc65f8205054605fc1f28d9f1f46363426f8d3d10da21a426480db271a34d269ecccd01fe32bc21b85ef1b1a07d46b782a505464acca988d64999b364c1eeceab04ae348a07fc20503ea0a8c0bf83e51a7a0f746f98d5501c605e407f43dd9aee34f465f82a50b22362475b8d4f1ac234d41ee868503a6178cb0784cb1a8e34e402a85fd199a35146a180392c3251fa666c5912c1e351c0bf83e5181611f46ae8d4d1a9218c4219848d1999362684e82049aef0814151817f07ca4e3469e8d55197e16446a784df2c1e351a69ec5ef197e16447848d3d2c1e35dc26f8e71059636026bbc58b0b1e16446298c6b1a86304468a84a918da187c31a4d438b1e162c2868c6a9a2b32fc68a4d3d997e3ac41658d929a2b3a4c1658d88997f08140bf83e5261e0a92102c2051a7a0a940fa870d0bce32fc6d48d6e997f079465f82050bce0a9438681f51b5256046f94cbf840a0a943869116840b34f41028d9f1c6a094c6984b4f854a28ee38b9338840b0a942c5858f169e081468a8e2c840b2d3c0fa8de11a7a35dc1658d4301c60a8ca1582048997016c686420594762d3c0d8858f033e32fc1028e210996388c6828e2701a6137c0638a14840b2d3c69e8d77197e10f45e9885b1026178c0fa8de1054a369c181830f1b564b6c02682052aa61f626d3c2a505460d3a5a7cd3d058e2d3c6be81f51ade0a946ec913f10b61f146ed8d651a1a002c6d3513f8bc216445e98caf2c1e36042178d2119dd376e69e82c70592376451d8b4f1a6a369c280800b00764d846c0961f25653766152858b0b1e34546c94da79a7a0b1c1648d3503ea35bc071956a969f0b1c1648d3503ea35bc07182a328ad28ee69e85ef1b1a3a8c1638e288bdf1304999952d1a9d0ab6aa08dfe854b0a9415182ad1c3617bc70082c7059235cc97c8d3e8bdf0a941568e1b1a7a35cc165909d1a7d0abe00d8242855b0a940fa8ddb055a34fc0d381b1035a067c5d78e0f0bce1a4c151817f07ca1b143ae937b1552447a156c2a525ea385c6b982571a0107d615282a303ea0ac415782ad169e17bc51d8d3e969f44fc6b045ef8e1a4ce4081870d0b16163c5a741f585020a8c6ec81f5020656520facdd905660adc14082a5054606c40d6819f034e1e5494d83251c3635cc2f78baf1c1e4ea46d381f5120d4ea615282a3155232e49998e0d27524d9470353a9854617bc9b081f5801607d29b2c43726a54a6e6ec977301e60a040bf929b07c9376614082a502fe0f946ec909d1a7e5dcc94dd30f1d6d44fe70d81ed1b3d42760bf83e502f255b26ecc2a51c02350c6ec929b03da35da6ecc2a51c025604716858b0b1e1c3431a42a5854a34f61518102854b0cfc151817f07ca0a9484e8d3d1b3e)))) (q (q (ReplayFast.packedGroup 6 0x5e0a003c0072a9a01446ea95a51a55014602890a3000d01460288baf01fe06f401b86a907d6216c44580db0092334c2c881a72c1e2aa416f809702be33f469195a91a21025e0d38aa900a20bc4a528baf1c5a04a47004051800e116402895af060e3ae2003c0510b22069cb0786a90362025c7408e71091a001c7588455180d025e5d780ff037a16440d3960f0d5200dc1f5885b0f8a222c04b8e791caa04a495995a91c1236c42658de6812f012407f8037037a036c35483eb10b620ac6698591034e583c04b8129000e381c38694a51b02249c17382d51c4632e46f2400781fe06f401b86a907d6216c44592810f8a06c426f848d000e3a1a04bc0ff006e1aa41f5885b25021f145d78591034e583c0d88e65091a0e3404b8db71abe373a0dec0510b22069cb0786a901fe00dc0d8828507da216c3e29281051206f49998e5f1cea12341c680071b6a07d49cb95e31bda0c3c26181291c1906f614480ff006e1aa414283ed10b601447408ea3037a0ab2144c28500a2116414495af060f09446984289aa9a0a149998dcb04a23472142c051050a3ae20dec0d9036201442c881a72c1e39c424686a900921f144159281071a001c6e181bd05110a169998e9e800f16e42da800683eb03642c881a72c1e397c35481b100921f14415838d051236d40dec303272d014602880ff0bc21aa401b886f07dd01460fa8dfd01fe1784354803707de218446688650fd6216c4158405034e01ac024858b0b1e163434380d927de56b41ea828b2e961aac1e18285036e1e84028890129be06f464341f58b1e1634183858103ea075c319952b01fe1784354803707de2184466885b1056219420283d700921a1c06c95ad2e961aac45f83c30f4207f402894df106d07d618380ff0bc21aa401b83ef10c2233443287eb10b620ac024817f03ea1a1c06c83d505161aac0db862a83eb160407f85e10d5200dc1f7885f11962184466885b25021f142c881a72c1e06c402481f52a9a42ec31885cd0c964ddc355866b0dd616d4314845511661234003c45f000e10322e6c581060e03fc35480490b9a055ca978cd28b9b1cdc0fa817f07ca162c2c6857b01fe0f9caa684828b0303fc2f086a9006e0fbc43088cd10ca1fac42d888b080a069c03580490d0a4a94bc185cd1d0e5d2c0db873d12010c1e12b82510e960c1c42c873d193a160242cc0ff0bc21aa401b83ef10c223340d3804910b21aaa2c0c591034e583c0d880ff0e862f042c0954d217625fcafc8d808b03069c6b58dc505ae2aa2183c1d501fe1784354803707de218446688650fd6216c41584050092160434380d92b5a0f54183828b0d5606dc1e181fb02b24ff41198da510891d2e12880ff0bc21aa401b83ef10be232c43088cd10b620ac0d380490e96140422a8933169e1cf464e8b090d0e0364ad688372e95327607f85e10d5200dc1f788650fd6216c4458861080a069c03580490d0a4a94743974b0b9a05744804b09809203fc2f086a9006e0fbc43088cd10be232c0d382510e9611544998b4f04ae2c225a7c64b163b16e43554b09834e1d0c5e08b092a8257e46b74b09834e372c6f6959d1b6924ce07f8257034e012433586290dd62c7442cd5f91f451d2e07f85e10d5200dc1f78861119a21943f5885b105616440d3960f036201243a588b312fe24cc9cb8303298e42ecaa681f583ea372a202c4050d52216407f44c39d624ccc74c4405880a069c58495f90986367c88b8baf1b252c2620284c31476367c385870d1b2604a46b94405834e57e420249339b6255346d0440589862d3c5848d9b24d2130c7d180ff0bc2216c35483d7034e163c2c88c9d08aa2b0c5638933080a22fa64ec0490d5203fc2618fa32e961bac2c581b51b252d3e0d3805d26c12c262618d81147757e40d348b3993a03fc2f08861119a21943f5885b10561aa401b80491cca1d2c72f95411bca1a1c02894df2e951aa607f81b1034e01242c7858d0b2210ac21684392a4a399494c8baf1c0e39c42f092a7273221846f288cd25da397c34286a90dd64de2261c1b101fe069c024858f0b223a6c4078863098610ac21684392a4a39945d792a71ce1130e02493e901fd06c60d884c31d1121be43288610fd623343a544c39476130a3a5c0ff006e01240bf83e50b16163495295452f05130e0d884c31d1106c63a581b109be3a143a581b101fe10bc02493332a5a55047498deb1a9a1a1c284974a8e97069c2c8960f1cb50a962c78c6e8363162c2c78635036203fc2178501034e1e1c2c5858f0f2a2d3c63581c30e961c641a6939705491d2e2c7858b18d605fc35086b718e2521c3d2871d17c222cc46d839d0e950a9607f8e931b66178496092b507d106c62c7858d18d1067e6188a0d0956312a07fc2a501fe391471f886f1c9a28ec0d8858b033e1644685848304ae25f49308d7c947711540d3486f9a163934aa682511b8d1e3e2e485c10c490f765bc81f9161103fe71f8591034e583c71c80ff07ba39446f180490b16163c3c7848d1c7655346e38e4d03ae18cc2ed886f0c6a4ffc5a7834d0d524e5c46c8daf136717f445f486f87ba14043c3879524c91e3e2c5858f0b22314c2828c5687bb0a942c5858f175e39141ee8d450c6a0a9472293331c8216440d3960f1c72137c3868e050e1a01240d6858f0f2a2d345f082e10662) (ReplayFast.packedGroup 6 0xc640d34de786da08fa6f2c5cd2655378e1c083b89bc3119c40c4ddb8c92305a002c005084d1d6e3aa875a9bb3364c0d343698f160da41924dd780be08626ead46b186d373e87990d1056e409a6e6c32706520b3c1ab4dcb8f6a16426e3c65d04ba111c1e587bb0db2069a116c22d13992aae1988aaa9b8b1404b7f4dc3854a08626dec1a7054a364c10c4db9862e069a67ac18319e9367639685d68dc7337437185d696c715445b14c979b3a325cb5191329b6f2f842828be49b6b27144f78a192d0e28726d9c4ab17950ce65b5833917e136c611a80229b5f1cc42eb47098b8e1c226d5cd4d1dd604a47b64da7a6363aec0948ed09b4b1cacb694da18a6a552a3adc75b034d367e98d8ec49b37516caa54d918afe36442414d938dca1b842eb454b8e5605342a54d8d8c76069a6c4c2370bad061e31f93210d72061a384c5cf0dd11bf637e8709034d047600d811c9b0b0ad47e94b3b96762f0a38ac7030e2a069a6c0c69b0e69344e6898d811e8210b479f4d81886a10ec9064d7da3d610ec8ff4d7790ae253c6a14d738e960bea6b7cec51fbe10c47f04d6ba3b23cb421d91d49acb3c5c8ba843b22e5358652a85249abf4dc407d4d5d982a5c0452c4d559efa3fc47fc8fcd298e4d3c82a4d5390ae1edc4ce87609a9f183c7354d4d8256049484d4d499e8e049483f4d479e5a5cb48ee4d459e3204948244d438d6e1ed43b04d3fa23212348904d3daf5a090a69dc5dd1c3222ea4f6c9f1094627b269ccd39073a0e6c53d4d2b805a01346954d3997d60e9c5264d35999a40c2698d5ff07360e7451a4d2b80f61f643eb85af29fd348e44384ba88bf43dc682809308bd347608e817e9a2b478416590609a27486c7a184312421344636c81f49a17327c1aa4d05a1ee123487a4d018586440a67ed369071933de4dc817e99e717b46dc4621834606a4078429baa920a6c089862099df253c3af4ce98e562b2a671c3bb2cae0bf266fc3c7075a0db43e0858c99b738bc5aa4549829a152266cc01303e92e162578b84999f039c08e4ccd857e0b0c8954b8797be0cc45c346219f8e0c9c3018620970b128c5c24cc78e1a189c1ab83550c063d2265fc5e3006a549a65cc6ef2add2b764a184f88f131e5c3c4871893c31b6cb5643ff87fe2b1c2868af087ff141456483ff15b9277e4ef89e08ceb17f433a4b4989960a7259acb35169212946eb4b49966a2d242578b4697832f0465c90090492463265cc24b04ae3f02633c67b2da92b2e31d847a8a8b151419d4ac3afaa0f124e7c9cf09562b0a197c32f03f22b2a513d71313d1284e5098c67094e289a509c4b1142532be395854a848b0ddc12240518e560142653c3c7253a069a3f2c0db02c200bc68987e501f5327612a898d84a6407226dc98d0046136c0a6846b0145325e6ce82cb0566473a153cc97057e0a9c82c4c97a0d20acc8ce4c479f62086c7f24bc19f2a446412890c2966b2cd459784a91665053e0a78baf8296008a4e9c9d3094e12c456e4b99822603c24bac4af12e92d3e4c680d295ef57c41bd4adf83961012220c1c300f21102296c52d1aa640a2565c2251f7a4e424ecc9d91596273c56488ed1c052b2e25784a513ae23b456e49d995962bdc4ec84a311da2b7a584d3450905200e22193f08e9b02ec13a471f84ce28da145c06300be05fa029c5e100661a1c1ec80d9254e0adc493885b10c206dc964815910562334a63828b0d56043438f87a10e9a5b6c46d809100a6200a51dc6851d0d280e15181f292b30dc40bf49558bc24e0a499c2b7298d249e1ea930b20a906c601d81b087bb0f2c1e483dd1961241606192d28f57143c3d59677252e3732480c09d02fd019603288f391e604ac093902691e73bd40948ed880cb4af47804005800a0192475c0052861231e0028a028c1300143044881800a2202459c0052f4521be0028e3690b30014463477b800a1dea3cec00528691e5600292908f0f00145cc474b800a336a383c0050e0d1aa600297328d2f0014bbd462b800a57222e6c0052f4116e600297588b670014b584591800a5f2a2c7c0052541163600295e08b1700149894581800a4ada265c0050d2d130e0029458880b0014a3143e5800a51a2183c00512b10bb600282ec85eb0014a0642dd800a4baa139c00504e50ab600288f2854b00149984289800a2412142c00525f507d60028954837b001494f41b3800a4b2a0d8c005251906b60029286834f00143ce417f800a06ca07fc1bb070e325c9b54051800a5e849af40498db21c62003c435091a013c47584ba800b16440d380ff03620014b078051000e28ec6c0897f1b0a5534623400780a216440d3960f0f0e1e54003952d00923aac74f8e6d1b36137c55481ed05ea385c38c8eb90dde0a9204bc5b308bd001e0038d5c80a3001c002805104ae3572028c00504ae01240288eab01fe001412b80330bca4ac442d87c51baa54b42c881a72c1e4b946af8dbc80a316440d3960f036203fc21684391cc901260d3858b0b1e115428f4005800e06c407f81a7009206b43ca859119d254b468e805119de07b4554960f1a024bd416e8d111a620c9467e842d0bc24e5c67983051126001426f86eb1cf9014669580ff007217940bf83e5000e33a4a968d1d07ce01242c5858d07e2218412a824b119a341467b954702f2553469884831e3e)) (q (ReplayFast.packedGroup 6 0x7a63d5821d1f6e456c0f4915c8f573b547af8f6103d3094c246842483cf079c0f48ca519a23e5c7ca87ab1f2533461518259084a341497082e519a25d0488390d9215e448c88883d71176076434385fd2601334601383db0126334424690d7220a177445d911b205a04fc42d4425979610946184cd1a15625fc8564ca5a21242c486d8f9922260f5c2ee88bb03aa09642fe885b21f222fc9708687225507a677c8efd1dfe3af44bf8efa83cf079c0f48257194a08747d88fad1f561eac7d74ca59d923b3c7668ebf19fa3b2a238ca371f7a3ae478f857b1ac60054120862d130e3fb48f891f723d612340498470930f095c7f18fe11fbe1eae2468d3a800f09dc51b8d09097a08ec32a861b0c2a10acb9283c9060608a40ef867d0cf619ac06294970f560d5c1518987177a327c2eb863d034e0c4c66884830b7618d44438ca51a6a49247b69131248a59a40034d35af7e4564ba6911d1f3a4454013800699a30d5c195926315023296bdd82a32f7e329488e8f9d21ba42cc1ed809304b2009c0ec804d21fa4b84172913320660364a0d94c6994b095c10e8fb495032ac456a8acf259e2a025dec61b0c2a077c33e867b1ac60c5c00a8e0f04792ebe10e8fb0930f0f243738c650c7a069a3d5d49704ee28dc68484bd0476195430d8615144a5c9433e867b0f56121424183f3130d2a7e7b682212261299e2468d1919a212ea4c3c7770c6a299c4c697bf153e3a04082801701c6261a54fc3c903be300454f85d70c7a2ebc0d3498da45626348984baf9ac60c7400a837d04792a7ebdf83c9064232943c381cb177a3a02533c7770c6a4ae4533938d153d299e95c83c91a6a299c54fcd9f1cfa36aa533c2d902020c8400b8d62910f4494927825720251eae3bb92631ce91c267b28221225119565129725146e077cbd6823f04825a7c00a80d31ac6263c0e78dc50caa358473485248cab5eb432a8357051a0ca4364878b1b260df42f48383090648c460184251775195695c83272ab2364c2f48482847709dc51b94b709064f5c06780d1097a19f433d95590caa185430d807d00fe08ec22a8a552572525c931423b83be37b41ab8deb051a383c3c58d9306fa08ec5d744bd83be19f433d82771cd6185430d87ab2e4a4b7c25e9485039e1454069878726e61c2470744bd8f5639ac30d8615085609dc9938a370cfa19ec33580c511c20d5475c84bd292a120c95c85bb036a15ec88690a721ca12ec443955a897b28dc1aa8eb9264e12f42808449089e3c7c2bd8ab1153e2b5456c93912a2a4fca2bdcfbd1e2a087412b8fa689e32ac42128ad8897b4c9c27885bb25723ef475c8a2525be5c949318d5109fa13e478a878b0af612f482c457b947a3a0225eca371a6a15ec1d684bd047915ee9f1857b1f82165453344f1a5723ef475c8a2525be10ac51b81df018a115c93184f11aa24bc478a85dd1176217442f8885119612fc2ca8fc11fd641667a48f8f201309648704feb83be379c0d389bd0c5a55743254fc19fd6095c8774fbd9d8a3b6677a82571e751eae7358277146e01aca5b8455090623841aa94971db21eaa7d1c2531fd93d2612a82571fb93c7e7c790e521ce438c4bf90f09db328dc2418ed925713c2612b91ea9db35b7c5be8b0b065e30da3d5ca9f15aa1eac56c4eb9a1d23f9475bc25723fd39ae13b8a371a125eb4120969f002a263c75b972501a6073c47083551cd617a431385271c2e308495c4e6b890639ac6be8d6f04ae586a75bc2770cab5eb4b16426183f219541304eb1813a008a755c23d023a1e1a563cac90a0a2b1a751c3c706ca06f414282fc9ac30d5c6b04e9f8dce046c19382d119a93a6e74d8259049a45ea74dd1df1d3309448b84e93a2f2481c1288fe89d13149c743d3d90eee30826f6cdeb0792379c1b58dec9d0b335403394449bd70f2411f87870c7a37aa4acc3c912b13a0698d8e7d84ae019273cc2571da1256608d8959255539d6aac92b89ce35ee47388251279139c67c7824b1f7539b616b82e3064939ae5b88ac117fe300c47b8b049cd3046c373828d06511ba630186e8973f00544c74a7386422382523c385073a291a4dbc9b714e50e9e1cd83a7071e2e7a521d60b1485399611f823d0b8e5b6272dce5b17920e445cb4e5f8f6e1d8272dc39d070a2e9272ac5b909960bfa1d1c39507420e8c529469b8d360be269ac1cb07561e1a666cd35199a0b0484b4da79b260c926cfcda71b3d394604e96169c9b1b24a294e47838259c2722c4890ac2552a720c50f16a138fe6c9832889e31cac2a684f1034d190632085d69c070eec70183b8956f141455b47318e621cb47054e3b8b1a4b5271ccac515b6128c5744e37a6c6522271ac613194e07d41dc4e2f8f521bda716cf29238610c48de4e298bc21794ba091349b5f0e043968dae9c4f0a341dc405180a2069a711c7930f0a1c62710cde70f29386e24691f69afb35f479d40ef81de4aaa70bc6052899383e1e381a71b3b06cc6ce47978f2e06ac27e4e0d886a3db25fbcbf71c1a3d5421c8f649c1b10f421f923a9c13049c79c4e07a21610b488a4e0586de14fc7234e03859e0e023f2d06923f23f948f987e523f9380683491f9240247946ffd2a7270e28ea6f3c63d1bcd37f6399963c9beb046c0bf4df389061224234857893970cb44e5411d802a04726f6c17f1bd7) (q (ReplayFast.packedGroup 6 0x69c96f94b7000206bc03584831502029c1ee8b05065e2eea053c0a7087207a2029c2770cf619f40038a371a1201ec30c86130c3e014cb9292df0466525cb63823b07fe4c9c54e92b9158e30342bd910c87ff077c2c8863d041108ee11d83ff097a491421f8f5e897b10cc70643ffa3fe44a49218f65249e08841ff423b84760e9c12b84bd200e10fc76544bd886610d4bdf43a7ae2a10fc2198efa8477221c11d84371dfe095c767423ba226095c802423383be186430986ff0f2a383c31e823e80f7077c309861f1cca108436d8ca680a728dc309861f0cfa19ecb0294b7090601ec0298bf915825da46528eb880a7187c309960503be18640f48053046648d4219923c846710e4216924483d344a491d9243202e3a34129842f244e3884443407b946e120c30f86132c0a01ac114807b17f22b045828bbb2816209c411881b109a5da4886822513023d240fc8c051bce372c5b8407b80f6029e05381e904ae339c21984391ff507a6703843308724412053c887014e095c7fe842f2009029eb11910880f7077c30c86130c3e014e37f8e0f2c5608f2003c67d04ee19ac003807b2612040cafc85eb24ee0a8cb928a250016009402093d300a60c0c11d977305a20bac1bc960b065252243c586270ec210ac1848d55014e46147a5921722a642048d99439245d029e0f48251209244ec8bf916d230e075402685dd01b2249c0538232847749dc02080252bf22894b9285eb02064c240ed832706421e2c3728d9305be0b5c14687610c4e18b4b05842b04760c248ef8f4b024a4202184c3a7148e29041c88a52847708ec1848ff108e3093c7df43098bba0fb442f88cb0c960c241d383912a1d0c267ee81e9024a3df211dce9b04a209646a241d783ae09641278fc283d33c641288ec683af3fcc128918080a709dc03d927700164f4c02080252bf24b7c0819309000e19f433d866b018a23841aa895b016a29a40f3843b036607a430a844903ae47c48388fed1c2a45ec74d824d2b3e0b5c5d491a1115e014a0ebd5f924ee0094020930903ce02d421d81b30a020f5c2f5810303b617741f6885b10ba218c3e28885097e08ec7dd8fa71fc2075c31985fd25820e3440284dd1fc619fc2eb86e91b1908ee98481e708760fb442d882b0546094474d9139208e567c16b8ba922d61a1ca6388af0612514c96441e98876149c2c984bf110a21741f541e7a3d63f7c128917283673a4c05a9479263209446cf40b59e2e3cec1288ec480f7079c11d81e9144a4b7cb9280070cfa19ec13b80b50c2a186c224844f2bee01ec0d981dd27a60c5c00a858f034e383c4ce872b07722b2c29f852e836701ec00381e91dde08ec05a844f0ac600b4224861b0c2a10ac0f3881d0cfa19ec33580c50366164c25f888510ba0fb445d95f50bc243347cf9135049a4b8429741b3ae4a4b7c29086e7163633540d996a880f7001c0f4823b016a11245e0844f0ac6186c30a842b03ce0c0c51292df0cfa19ec13b80c51ce201ec0ee93d304120a2c0e795590cfa19eca4a863b0f5501ee777802d009e4b5c03d96f10fae1f6c4098865041657d485b40b583ce08ec00381e91dde2894b92881d04ee02d42dd860511e2158c21d84bd0dce295466a8dcd08e20d5a25ec5252e32108205ad4732f5a079c11d800703d23bbc5129725103a09dc3358bc1086a02d42f48da30c4e4d8c6c99489064e37341ab852f2c165d4205ac81d1dde2f04062856309e20d5c15185270b26073c06980b527a600b421a84bf1106222444287c5102221741f68cff097913c640e8eef178210d47388e89039e034c05a93d325ae2b320f3c00703cd12f602792c1081e42dc2d7865503d508ee00381e903ce207477793d9087e525c51292df2e4a19f433d8277097a185430d84f10ae216ec11d4655843a24c22b8d3d906ae243c22b88f1193e175c0d986e70c6906ce0d98dcd055a069c297863b0a7f120c4db44f184ee001ca4b93d903ce1ddc31a44bda7b230847438dc50dce0d5c4788dcd065211c6146852f05a6290a100c20108e25bf46cb447184a2095c6b3442580d6302c2b1843915822c145dd8bff065f0cbc5b841e983d21154bd694f9000e079c1e4827727ae19f433d8527293210949f585610a461b9c52a8cd5034e0d5c1468734884b19ec33e800701a2033c13b93d703ce07a422a962b2182149ca4c85232ab239c41ab83c90dce046c66a81a71b9a05fc146852f0a7e26dc2b8815483d3001c0f3949727b207a4226823ba88a18d2104c3c90bae364c265811683d3519c9ec41e791c20d54738400784ee001c678867d24ee003412081b30b9e040cafc9725144a002c6b1863d04121ba436480852f5a171c0208a372612120c684822903d2140411d851503cd082614696832d860c84104837c84772ac4278838307360e74b05876114d507a6aac8277292e115c54084290dce079e61d8b0b186e23dc5be400784762894b9284bd079209dc51b8d0903be19f433d866b018a195421586150c36001c2808449292a113caac8bbd039e034c3c380b526e6383c6b1862d0c7a1b24238835706260df41c184f1084a079c8b081e91a7d11c651b8fbd1d7211c478f8987159e329670d91f0977b28dca4a844f2ab2112430d861508560f2411481df0cfa19ec3358a8108e22ef464f85d70c7a1eae0d386e70a41) (ReplayFast.packedGroup 6 0x1f403f8cf6977b53cc9e94ba7974e088410f90a8974f3bdc10d8f0c97433b8481d821d205108fe5d0823f087e10d490e4ba19e86489421b921a8ef70684667877b05fd2df62b983b292cb25941dd4b7799622ddc10f821b19552dde6588cb7043a35c25b7d2f11e5d053e4dc814e96af5c947e34b05807634ba579c4390866478a570c22104363c4228ec6e70a390a9665882a4959f1eec33d8701194d2ade62f8cd4954b027c0114a81839e034a2a5c4190836152a529d1dd21da094c7f44a51a84214824c4c1a10146253224bc033092e2622522c38507362912523c3c9129a008c0bf80eb0651290ebd58a431f8a091c7ce4a43849a094c8654a41957e0cd45b749878f4a4d5249acaad15d22ad47488aee92632ae41988aa4925b2adc55c490f95e6141457d414b813e052c01148f7986e2f34a35956291970b7468e4889979a4b4461b45c39d5230da14bc6e702364aacb6085d718020a5c1da436987760ee41b485c290bf16e435e414b9372052c1dc4827821e2662411c6d9194d20462bc84888fb73d3479f8ee12c123c8a3ebc85707be1d823d5d17121c2092c8ef4787864e0ca416883568e3710ec69d46d58b7a171c69681f08cab507c61d464b87720eec2e1c28d070116be1938e130651163ebaf8d208a4b4a0c29245718ae23bc41278ef68ae3092c12a8f188a7f0b5c6f1452f8a5e170c1268253219913c680b912904a6489a25ecae1068e2aca212cf9d193a3fd20a7c14f07710ffe7cc82551fe50f767dd824f1fb90e9e2de85c90d790e2e23d853d09110cbebb2835684ef0e9c8899125086e3bfa130c2c127d1014e21d805284bf38641f6423f9e8210cc7a3423b86920d0c528420992860822115c94d06a908264a686e88403143ca2941f9871a123469141b386920d0c5e340ad87760ee41678dfc814f45ec12391de81370884160974c80a7013410e96f0800f09dc33d867d000e187c3098619014e5c9496f80ad047e026c081927700160034007804127a607e4029870b0dfe1c5c3ca8e0f064e33a43a595b31c6a0bea029c1f900a6026c9849277001a002c020810304ee4f4c003861f015a08fc0538a2525be5c9430c86130cf6525c0d99773050a35dcb05872b0c7615e49c941b39f8e2a740d941f980a6026c98492770016040c13b93d303c6001c30f80ad047e029cb9286190c2619f433d8d09090608cc4c78bbb160a2b0410086ff0e2e383c1938ba116e208ac0fc913884032b04a4b96c717fe2ff49c8850510a23a4c40d834d044607e45b8409b800e187c056823f00a61864309867d0cf609dc100820904020984003861f015a08fc05392df00a61864309867b01350806003861f015a08fc0538a2525be5c94029827704761bfc38b82011ce2163c54e93d31f8d08ee003861f0c32098412f823b031a014c5e080a71dde2074056823f144a4b7cb9286130cfa19ec13b80c5292e4f64b63832f0e02383c44082010b1e582c9e983b5181a0a8c2468127207a424cba9902e865f029c02993d91dde04ac7384261800e187c056823f014e4b7c02995b304021b743808a9d1ce1097e003861f015a08fc0538a2525be5c940298613131e10842c786db040108ee003861f015a08fc05392df00a61864309867b2bee08ec37f87170f2a080473881cb01a602cc67482328477029c02995f7000e187c056823f25be5c9430c86130cfa19ec13b94972d8e08ec104809b8e020a141008ce90396026c0694209841239c211dd3d909065dfa056c0a7144a4b7cb9280070c32184c33e867b04ee08ec0ed9309020649dc005800d001e01049e982610e161bfc38b87951c1e2204193872b0e960bec71a95b3039605f467480d3090602b42ba851715a22df45858c33174e30f496181f90daa097a130c6190c26187c33e867b2462263c2138d090db6347c0d38e0f11021a642a0863b0e6908ee05392df2e4a014c00386190c3e09dc40e8eef086a10ec21f8bc10ac64f6447886ff0e2e3f1c73892d707c256cc1008b57066224b2100c6190c2619f433d8e0f110238d4184852e814f52dc003823b04c2583c30f8613299e341c68480a700a609dc30c958b0ac61c5c9ec832b0c3e08fc309867b0cfa37bc707805d299e1bacb158087004a00ec100828511021c6c395863b1cb6266c63293930cfe0d3c2a795cf05462efc964933e84c3001c30f80a7047e1864ac580530c2619f433d82772bee52dc11d87170e02525c70782612c5633a42c881a7069e0804172852f1aee396a130d3d9103a120c2128bff288a5df211dd4b7000e187c05380530c32562c13b86130cfa19ec738823b046508fe058893484775f44104ca9d0b2218ec1044233890607a6bb48ac0814f014c00386192b16207413b93d7019e034433e867b014e583c68481e90e2e4f6421c94b70ac507a630f8613299e37bc30c8a5503d21c2caf2962f2fa2383cb1590c1296e08040d3817f0e961cac31d815505fa4e4c0b8838b0a5d07a66f793d90e3210e4a618562814f014c00386192b1620745e094b700f710b42b14053800e187c33e867b04ee077c1148a371a1201ec0299309020657e467884832e4a4b7c653897704661b2436d923117f22b045828b712ed22ddc130405384ee19ec33e8007146e342403d822903be1864309861f00a60cac38b8701292e383c11f863d0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c62e423984d626d20d8c11300fe001c22681b103be09ec135879b0a321b6c04196a1046a08e41dc87b51b591e6e0d88007022609ec135834d05ca033c03f807d01a21e6c0bf811d136b33fc142479b84f609ac0ef8e51029e1c94142477baf0e58ca296ce8f2cf906c6067807f0a5a068405181b11286159605889388a5b11340d885192d8d06c62268007019e2e04278832b093a01ac6f6411380fe01f406880cf10ae14bc2b28357069e1b74758852d02fe25340508565069e01fc42b80d1019e01f429783570dba3ac4296817f02263d840d8452d83420ca413392bf27a906c603e852f019e034403f88570aca0d3c75881b10a5a113424e83571702001c195806b02fe046c2788a228acb14bc42b807f00fa03440678007089a0cac3cd8023013a02840bf849d189e15943bd835502362394079806b1f5a13c44da4e9d84b23a727d6c5210c6a221a3bdc07f00fa03442978857019e1e6c011809d02fe11341a6877b0a32020c7c98f8d84d608e43898dad8b9a382a278d4b709050ffe27883ff04ae096487c4c4f81a2033c297807f00fa11340038c4f10ae1e6c011809d02fe0d343bd8519010609ec11a8dad2eed14be7c6852e9f571ed44d787609f3f171c99a93f49f3b0db41da4f9784ba111c1dc814f070205fc7cac78d062a09d2627c85706aa0d5c758879b2eed30c66188509185526d64da96f723261ec46274f93800e09ea7b0c1050ac93d7e0f08311178d3d26b62836786220d9c0bf4a23963e288a3cdc1ad01ce0bfa296c79b0a593d066db839d1e3f31fc2828c709e2314146344f0d846a2532304d3070c1126d693189b52ded3bf63ad814e9df718443b44ef193325bda758c31101ce3ac40bf4ecda02a449c124919098c312ac6304ebfaa7231c26f3c1a11bcd3aa60bb817102fd071e93181c69d431d4c2c64aa78dba291a520caa70c922902550c931154e12a45504e938b7a4dfa697c0372701039e0738d2e88974a8c2258b1a9d231cac0d347d389221f4a746c36702e20eda4c8c991192d2a6e19f8a9a96b32d742828b5896430cfc5904e8babd2173c3c84ce78a8a339a73acc151822141473a4b2186862c82744ca0b08f131066208509189d18de31b863b050a172a6c6c3df0af1282e31b8d8c895b282c2564e87958a2bac2578ae89d03133c68f4c2f986e2d0661c84af17f52cfe56595db0b2104ce07c813296732d44ab18b2294174b8c50584ab185d235e92e88d6963f2ce45a084a9167d2abe54a8a8d09522a5a544ca89155e0d0c58f4e7d867e568273acc1b177e30445988399104d37065a28b5109522d4a55eceaf157a0d1cb664abd9b822af2735cdcb069d39962c88dc29cb7386451b4e4d8eea4fda71ec6d91cdd1d8e3da87629c6f1e5c3714dd98792376271ad6850c692aae9a7893294832aac5204e27848639441838e4a92cf1b744b34d098b8e16fc3124cd199a23422710d2c30a1a24c270dc50d186d1b9656b950288531b943738d9308ca10a270cd45b251538561808e2705f933fe31e90d519fe090a624cdd31c2512b65048c2d095a3122709cd910911383668d896e97ff28dc24148d791ae2ffa6d0c4831b421222703cd5109112a86550833115652a8e5518343066a2da21c4caad156a0e245774b97873e2e5a6f7d2c32f8137b6bd289209b1729d42828a709a1f27bcab18a18833b06740bd44b3aca2362cb288d0f09652b364ca84a0836706cc5664dcd851a0df43c585ae95b306646e64ad395b214245694deba5465d1455b4b3d801e4cea490cbcd186e24846194a2396422cf44908b3e934b12d401d8081134a288cb144de7833205ea653c7bb194d378e15b93989b8b0d1c745456590ae1592658c44d196111062868440924f00dc49340b38166034a6d9c7b128250dee396837a8d7f0b5435f412f889a04ba6d3c0071235365e29a847d0b7e11e400d85c109b135de16b83650b8216fcb7d8242854b07dc1524461837e1182628c3432e8506261ce818898971ea49ce4bcb8f624e524b3d6c112cd283650684ab0a1e30c2506c50f141927ae4f58db317a1228eaf68ad4838f071c41d8c510f4a312a0e3ca4f14ca228c5e581c713d535c61a489f29ad34aac10896a8858b0b1416390729acf30dc61484ab140935866c8857f0d3e37cc2eb4d51a962120a320c00712361902666cccd29350e2e1c584829a8b0cfc5934d3f867a0d0c54a4af9987e2be269dcda703ba0c8269ace370c4d31161a38a2c98872bb41a38ab4987f0d0c1a48bf095f32ae41a38af894cb312c61f8e3d17a1228e45193e710aa043c45c8c4518864e6c5324a89955e2a224d2d6c113492e562e684fa86732e5419c4d2f81d605fa1bdc29306f534b64bf91f49a47184c3dd89c11d412bce57991e5085e47b25dad44917690f463d383d09a3b31fc5d8838917c934262838c3e99ff0dcc17f4cfd8b9e18f437481a6974b250c27d4387870e2e92320c9570c8133de4d38e5e99e3164c2014ce787ca2162668c50d2ef932de15683de99634f5c52a812e8dc71b8c0d34cab934e0a12652c7b70ec901060208d68993b19743054991a0ae10bc4c84c6585fa0eb41504475813e11d262fc28b25b1308630d85d695bf0eec56f83b4981b0eec1da95f306221012605c5b9284530162878e4c97fb1ca472f4bf9868622f25e3c1cb019e) (ReplayFast.packedGroup 6 0x1144699950288a3498c443898d084a096477843679c8a120a108c27f019e02c413d82110f3209d2108c0b1038e0d5413d821125a9071e38680b08177228c55888bd15a902c6058836706ad02c605d836706aa02c42269295288902ee05880bb04f1052e6428a79278e31da089ca150a12286a05dc14b0cf619f430d861508aa114c1b383550162246c195806b01764a4c2d3930d0332066c23a8c9f092e09d42eb8b090c7a162c18981131cbe38341c1847682270ee423982fe8177052c226945b0cf619f430d861508aa114c1b38355016212d448d832b00d602ec244926327b2221c1338497048618f43af84508177052c226945b0cf619f430d861508aa114c1b38355016212d448d832b00d611d424b856b05ca269405d81130f161b845848e5f136e071a2b5c54f0c36185448d832b0ad6162c36486e106260c6417f83830b2e18d41d88a4f0b324f644438b0913d51666b1a9563104e322a2cbc3b91d5209a431a93d88ad7186c30a899d19d21cac2418574892f0a34707878b1b2608dcb7093f488eb246c18b826d062a4d64bcc8e0f0eb63aa41dc4451936e1142239d33d02264fea228c9eb033e20ec532845124de209c6154451904e281a211c5a11d2215f205dcb3d096a246c01d935905a6253405d8422889702ec9fa43678c3e052a14ac9ef20a22f920d8c10d1711052e058827e822700ec0ba816f11d502c6226832b000e033c068807d00fe044c1c181b102960d5c1a78b810162125c48f836704f6516c23a817f062a0c4413a93f5052a1e34be983b5076615aca6b42959bfa0a54239878d11d90d9e00380cf01a201f403f81130362052c1ab834f06560e0c5c080b1092e1b741b384510912112c3ad87550ae65e4c7a483b288970d9c228848902960d5c00380cf01a201f403f811303620d3c1958383170202c424b844b04f62b7c7ca95f288970c44746817e86cf001c06780d100fa01fc08981b102960d5c1a7832b07062e040588497089a0d9c225845316fa122224bc0a127122a9a225c0cf01a201fc3ce807d06560edc24b8f5f1b92325c2a78b3886cf0d9c2254497819e034403f879d08b20e0c03e8007076e2f1c6e48569129a153cb3e8db72a6a215442584972bce1dec25488f8892f2ec42998c7288971cc414ac381052a2a920a5c1b102260e0c03f807d01a2033c226832b02960d5424b94450a2a046c22580b102fe0f94552449782960d5408981b1070601fc03e80d1019e001c226832b00d609ec12e945b088e125c2cb928b08ea05fc085831504ea1e143c680132fa6380c9dd8ef11039165e003827b02960d5408982cf00fe01f406880cf0b2e1144244859913064fac29045998ade14822cbc1130362052c003827b092e01fc03e80cf0b2e0eb4009932104ea353c3ad89228b2f001c13d8355059e0344067898307564c849ec4497859e1404003827b06aa01fc03e80d1019e26e44c18e0d0c6911de61988271799052e08982e5054606c41c1807f00fa03440678007018a1134215832b0dd62e041a6827b04ba516c223814b0a321b6c04196c72d420f940d0808d01423e7c472847702ae0eac6e4854f0a6a11cc724847d0cfe1a64142864d27b220742b1806b2b42125c2cb8c7b18fe361c5f245978b32165c5da88f5079a214440d82270a5639ca472c6db00261ed44d781a688ef0ee43988e028297001c13d825d088e516c1a682e500fe01f406880cf08ee052c1d58bc71b9215a4990811d11c911de12e8447251611d47cf817f023a11da497c0130eb5052e003827b069a2e0403f807d01a2033c0a583ad00264c843e0d39704e9052e12e844728b60d34167814b077205fc465811d07ca1f04a47954b11cb3e7c23d47c188fa187430b87010e6235823bdcbab0a66315223ac14d08e906c6089838300fe033c003844d065606c41ab834f170202c413d877b0f82239248fc5192889239622a89af050a09ac9ec47c197021404a228453090637523bdcadf076a3c344c440b180d607740f080b1125e335448f893d133106c6067844d02260344003832b059e0b940d88355136a09ec1d8825d0f82111c5db877b11ca3eb23bdcbc7021601fc03e80d11b92033c24e84550a9e0e0c003806b07f226643bd4bb7819e03441aa87c1137314041fc8634936b06c41aa8113059e01fc03e80d1019e001c22689b504f6260c4dc8455110d26e628094451a6618d23cdc79b179d26d60d8835502260b3c067807f00fa0344003827b1306115400981b106aa044c16780cf089a12741c1807f00fa001c195806b288a26d49c48d330c6a26e42a78485269a5bdc194810b133126e600380cf089a06c41aa94451a6618d403e807f0226004c4da80d1137205fc18c875b203644bc12b92549373172c72849b5800e09ec12e844706aa0344067898904ea05fc6a78efd090a03f493193d8930709742238f970772053c11a822b02fd1f0603e8007288a1454373811b089633543e0817f2f26339a4a8cbe10a122fa23cdc50917a906c6067844d00fe01f40688007036209ec12e844713721e6c28c808312a23e3405148f5936a0f3c5da8bed17de2e745f993db11ea260a5dacbd909522f9a4dac84d109e20fc46d89b517722ed45db93db191d2ed6324898317692ee65dc93db192526d642788db109a20fc4da8c7527b62eca4dac4a91756)) (q (ReplayFast.packedGroup 6 0x3ac408896f12b3509c4908959123626224b7ca8912de24ba4c4c9830d1e269ca8c49838df62ddc2c5496f867e204213bc5e712ae287c3488bdd04ed2486a13800712b22484544495992de2564570496f9e02087c85989598bce4c7a490c921125d24f62f386250c0e3c52497c50d16a12486a1381e5000e23de2f386250c0a09da408ca8911ee1e7440880eb11ee1e7414dc6fb12360004a13829b0c2632dc2f380010d8a245e347858a8537179c00096d50f1e18940de86c50c0e1d4c394829b2b7e3a5c03a89ca91ef1e7407588eb80021bec38280070bce5b540d3878f284e1b143a984248f830cf42868ab881d703ac3e0883b9076519c47548f58eee084c478821502325132475d2bb03de4d8c8a648a3a1d2165403989fc904f209c77a483bae42481cb9092bb03de4ab2408c9c9152a12c403a8f628f8303ac55e47659ede0b041618f0125f23b9a075c0eb0eca1dee08192b88ecb03ac0818e7729ae1f043b2883b0ef6277459b807310211dee03c8f3d1e723cec3a0877a907739dca6b876503ca43cc77a90ef21e21d04bd88827887e43a23b2c8270eca2b1a413ce7729ae209a3b2c6db0eca1c62413c50d13ae2bec03a88108f8339dca6b80eb0f822cc454780070a1a01e45ae938516bd204679e8f390e823cea3e0c0eb0f3a39dca6b810303ca43cc87790f10e82573a3cecac50ec7143457440eb81d61d8a3bdc50d16bd167e003810307061dec544859f153e0d0c59586491651167e54a8a970b3e2a1a3bdc1030ef51e6648b8f008ef70ed400393d906ca4e2474b8a9a830714341a18b2681d739dca6b818301d50b1e32481c98392193cb93418384f202dcb928ade81d703ac0c182c72ed607ba163c18301d60b1c66d8a52858f060c0759467058d060e55e80eb8306040c3bd80eb0c120a765988079151d03ae0818e770f12388c8cc827f04f21eec30c8dc70b22132c459829d046e03ac1bf477b83061d8e3b187658f7609fa3b1ce231cee16445514183800e060c31447039b3243f415e9132874734548704183830639dc3b18103084a165c304949f087e0ffa11fd47104b23c520c1c00702061094297818327122a3c78a8ba704b209540958ebc8307040c8cc8a891cee1d8c0038d090f1e1e240c185e90c4a181c302852f26e61c0c0e583a3047d1c0e07385c3053a4c8c4ac83a3174e53ea0c1c48903050b1e87691dd058e48222e1c0e7053d165e7ee90e104ae477a0c1c1030eca18243818597000e14bc9c4878f03062cb403c8a8a830710948cc85c314aa0a740c18d788ecb040c2cb8703000e14bc9c48b571bdd1c0e081827b0b2d170e1b5977e8b2f09e42cb8abd0b85182677a8f2d04a63b122e1c4250a5e5c8466d82671e2a079480494708b2f09e413f865d0796215c73b858b138214bc1ff82690c7e15de40c897c8ad7265424d405dabf2017229cd731078a464c64a447388e63052240cc3b179a28145688c330f5a5eda02ec05d06df0f2c13ccf9304f10dae2158cd0862b141475f40b1a6421da202ed4b700ba02c4044827b800e18a211cc11b163605fc26c85390a86120202ec70d00b9051e24484830a762b2a02ec0b10112182405890c104720d3c044800704f6033cb15832b00d6051c1b7805d06d6372c39187250e4e1ca426c829f04864c1413a8427062a1c5c68f436fa8b60dbc2b588d704d620722b5cdcb0e461c9c26c88d7163624821b7c7b51cc22cfc24141478162430411c942b069e0224003827b01a2033cb15836f06d615ac3cc8007028e34a41ff88d70ed24c843088de902a637d20a3c48909064c8431f8577278615e40a3960a8aef54941c58df48ad70d3c13a831515be14ba1b7d42b000e0cac035945b06de15ac46b83ff15be046c18885968ad712242418da12a962c6c2b4851f0ad50dbe2978adf1f2a30321b5c3372bad0a263948dca847302c4044800704f6034406790c12c560d3411c85c31ba61ef428b8703274e232c497817107720dbc0a9836b051215f42bb84828b8708e42e180b10112004c003827b019e58ac3cc834d0f81170e11c834d01620224003827b019e58ac3b285c324ce1dec3b486670aee1e6686a82848ef7583c2e1c2390eca02c4044800704f658aca2d877b015a20442bc85c311ae3b323b2c2e5069a02c4044800704f6034406794650f32499caf5962b2c0a51bc3b2479981620224003827b2c56516c3b2877ba1aa09ac14247658112033c003962b1f3e099446b881c8aef09d40568576847308e40588609011108e60588089000e09ec06890c12c565f4411c82ff00760c1c582802302de0174244945b11ae0ffa11cc0b10112001c13d962b05a608e429746098e2e374a2ccc609084d165e6928a228ad7374c244854f065601ac6248579254614f42318e7502fe54942b58311132115ae5a8850d167111ceab18bbe838f2efc60d839f14b102c6a5b844d0162071c00382790e1a0d54acb8451288a197433e85b908e611d44b78425931a3a7421244759a36540a239d59706560d54228867d288a11cc003891b2a0626743b2854f11ed11ce1aa8451288a185430d863516124f62228c007252908461328e12838f02c4226827f038e084422a94b706aa0d5c16a938919aa09eca2d959710ae01fc03e80d1019e0cac03585cb15ae179c96a8d932912291c08580a10906) (q (ReplayFast.packedGroup 6 0x2fcc5f78b6b0c924aac1468dab05b22e741c88f4a8c130d0c6db407181fe01c4a3d8c7f0c9231ea038c0eb0d4e1ac437d8617085603fc375833706de4bd417982e110ae182435c80710ef64bdc3bb84dd25561c0c3ce8b6f0bba0fbc430889d0a251e7622280432d425a1441995748ef743c478a91df048e45ec31c88c68d4f10ac07f86eb0d4e51ec3bb84dd0f3a1dec63d479da6121e6603282571b3d1ddeb3e864918fd1a9e21580ff01d61a9c3bb84dd18f610ac375877b98fe144c324889d10c2167a3bbc6eb2cfa0a8c78f8f410c92477c79d920b23d60b64bc7868723411a9e71180ff066e111402186a72d8e020c0d4950b2dd209fa353d67d1e3e192479d8073143223b435346adae4a09fa353cc5717ca193cbe640ff866e03ac73786dd01fe0cd45c640ff81d639bc36d967d0f161adc19b94d71a86153c1d883ad149e36dc3d8973110a2206c07f80f3024e51ec11382571b165cf45d840ff9b1603fc5d845b18d5a16c4353459f9e76482c5e991ea866f06d45748aeb0b3e03ac19b89911cdd0cde13f8337025653ec5778cc10c9256847b24337866e1e722cfc50d15890e561ce859e866f242c568861d13aa0cdc49c8394866f27543bb8127066e3cd23bbc42b01d60a8c3bb8337866e56823bbd1e527d243a4abb90688ecb198c4764395888a0fcca7d86db2d8e5a840cc80b2866f3304a7d4183a3f61854335848b284a1c6c96c91e9088a516a075c0eb157a1dec0758abd0306040c19b83950a1e2d44287800703ca3bd40398a18872b0cdc0c1810301d6001c5aa81e526923bd20c1c103072a03ac757818325764d6c8a6418381d6060c3b1ce4116a9060e0c180eb1579060e1ca81e503064aec0f790ec8307060c1ca457184fe0ebe13c80b72dd10e560758abd0ef60cde07581b481df192457740eb8ae203ac30e861f0c2e03bc00083950ec62a544958a9703861d9437d833703ea19344d08aaf116d0cde30e861f0eca2a5c49580010c2e2a6432483af151a2a1c19b8b63037a1cac5494765952e39dc7118a85150e372c2c88a990c920e745b183af268e2a4c546854f28822a2a3b1c571072a0cf455a439581de1dea0c4c26b2dd903be075861f020615c4215818901de2a54542850502562a44be3891f155e111477f93e91ea103be1ca8a9b067a0f24077892c872b187c2158a9b02560cf44968abb15725f1c48f8ab3088a12a47a88f6704c23bfa0c4c39501d6187c2b88763031253ec5758ab512724f044d78adb134232b40d581bc831303ac30f857115d61d8c1ca857115de1a840c48ab48ec715c45744673a4020ad487443959c4603ac30f8571072a2a5454b8a870a0a4f04548897915190e562b883950f6a264438c439581d6187c2b88ae903862bac7118ab50c3e25a41ca93c10b3e243c5718ca104fd167e9c8885311a2213c46d86490ce64d742ca94368ae3167c3bd85710cbf0cfc1a18335163115c636e859f020603ac3bd874903ba185c30f861d000209fc9c493510cbe07d40de8731153e0ed42b882212196093c87e465f9c4639dc6e5874904f24e24136865f14851d3e69f8d448e932b843cc46b5932a24ea347c21b1db5197eaf9831b15bd167e32f859f06862c8a32fc0eb0c3e197a0c4d391109e236c1ce81890b2a1d3a32fc7490ec6509c5bb859f01d6141434786af0d6a25245918b53169a1b6c30b8e0b03ea4f0432f8b448d1f1d2428281c30ec6509c5bb859f01d6185c34780ef0e063c5413c8b530c924ca459593c1169503be30e890d14aa1ddc95580ef254635a4aa486610e6206f23a4c763284e2ddc2cf80eb164e1d945af8981109e236c3a4861f16b91d964a586af0d6a26bc0de895d04f11d263d886a116be19241ce87490eea23f23b1c0eb0c3e09fc075861f1c46167c5a88505169a2d4c5918ca127822d12381d2672c9a5b1a347cb59164a2d6c9c88649073a214c9ae88d10eea19cc2ca93f68b3f03ac30f818288131c1437d8988830709fc0f2818285374ee462b4183820609e405b818311e509de05b827883075ba404540eb81d62af441d80eb83062a3c408827701d6060c3e0876500ea0cf408187031c4639dc54d89cd1b96167a0c1c103102203ac14d818300f23c0473c8a9e85370cfc075427784ee2a3c13b881101d61d8c475829a84ef204407589591242102448d942716ee179c37d88f70c26260c13b81f50d1e5462413c4c92795204654480eb81d61dea307c00713b903ae307876301d5183e0758103104d10260f2892e81d72b1459884090206079477a87891cee03ac47980730c1e001c2c589fd0db614144fc460f83ca183c0818bc3072a4e34870460f83ca141408182790c1e1b6c38c87b5293e211c870460f983e2cec1ca93c121c230240bc945b12f652fa204d4270812001c48d86fb0e0a179c5bb8c67110225ba264d2a324ce13dc27c860f2c9903ae26480eb29f2508a362cf39043a453a264c98d102203aca1392b908122b1400384c903ca2ccc4ee80731e72165479a44c9800e3bd445190ee8813509c95c85e72daa1e3c3128607158a2ddc49e89990c0a43944798409282a132460e90ea8813181437d87050bce385c0418115295e1b1443784089333095ca38498d81d620444c649918db653ea4c6d42725721d8ca138827925e0794413498983ea25be2dc95189023) (ReplayFast.packedGroup 6 0x1e2658486548daf39c448d89bd1b2606d451088b728e23c54063868f84ae3bd2225d4712ece3c5412b8ef521ce43940638a66866f03ac34786d725ea0bc419b844a8daf0194003891b01d61a3c2258d2306de165c3bb468f80ca1eec7118e770b222a8c2254609a4ce22dc5e0881d08662a72225c06501d60dbc225860905e2001c48d8d230b2e0f72304d3090f761c6430f861324ee1b6c005842715e61f52225c065000e246c075844b06de348c2cb8e70889714b4032861f0f761c6436d86090dae388c73b859101d6001c48d8d230c32184c3c4868f10220bf445180eb00ca182434795cf1baa5d9c17e82810706001c6db827908962604213884d28b620fc47583ab10660a844fd800f259a20b45798ba291d70ee47258e7091471eec2c886130896370a408c61f0c32184c73893451baa1a9e0c684828d1f001c1d883ad03a21a3c17e8c65002e039c48392d704d23aaa347c0071ce24d1475588b72ece06343b4848312f91826563850d0a0e2bc2225c00b002e112c1d582a088970ee41b58279046e112a1b5c215046e39c219bc12b025218246cf82591dc10a4e0058b6081c30a8452a863480cb0cdc070806506865b7a11fcd6304ce5282038cfc70541019619b80e100ca08fc075836b05260b7c038429380ca0dac71186ad066e038411f8dbb01d60bec93b800d0bd64c2413f868f0d4e185c241934505264c82353cd0904860a34551468f866e0384032823f1b7603ac07f8d29030204ac0948d391dc10dae19b80e100ca08fc93b800b1b76358c19a423f8a5e4e240c3cf15174e204412c8ebd043e3e2a032c06501d60b5c34780e1271201c674b8aa280cb1a3c070833701d64e2478a881100e20bcc0324071866e01c4070836b0d1e03ac9c48f15102208fc37581872c82228c1b293210465061e19b807101c20dac34780eb27123c54408823f03be1bac215861711460b640c38482847f077c1b780eb047e15c638286b10ae206f42c686390d7115c62f481df0c7a4354705801e847f03ac11f82d900c908fe71185e901d64e2417e8043105a010c0758617088a15c4353823f08fa126a347c0eb0d1e0bc473b8e230d5a231e9b686dd1b9639b42b881a10c951a3e3bb80e086d703ac1b582d7066e1a3c9c48e9725860382347c68f01d60dac1788e230d5b09e413f80b704e91a3e075836b26da1b743568e6c86d70cdc075836b1c4618042f382db0d621a3c0ef86390bad1a3e300879325ae09bc08b932686d70cdc070868f0eee4e24bb48e2114aa0daa347c0eb066e0384347836f0856185c3bb81df118e06f431e86b8918f1bac45182d927123c54408806491470a8c9c48f151022228c75e8ef91e0e3bcc01996069147087c97890a52f3a42e2408c21b04425f223bdcfa11c86433a347c7772712534c09581290d1e23ca3bbc12b1ddd1a9ebb085950d4e3c0c10d8f128d4f088410f90b4866b04ac09486a71b3d08fe19a950b047e5d82362c24f04aa42f235ad1a122d609447e545978c7218f40de43dd9d360f747f640a7814e43c2296d0590b2e3e8c87840ff9a861e2c73740e181fe038407592770bd6003429685cb1022188a296c0e124ee03fc6cf860904a24c6412c8d47001617ac98481db00e2143429686b51bb6573a35ac07101c2076c98480ff0bd649dc0058d9f0c1209646a38251263203ac178800d21aa14b416b86b504861b6470583ab0d3e09fc624857f19e2382483746b581c2076c98480ff0bd649dc0058d9f0c1209646a38251263214b413c827f04d208dcb7483b88a5b03ac1d68e6f1c7a09fc99086d71a121ad46938456872b14fc13c81a304e903fe6dd80e18ef601c4287833701d603842e586352c620e5407f8c84872b1ebc0e1850f072a2fa207fc52d07620eb4738957504850386038850d066e228c07080ff127a376cae640ff81d6038417988570d620cdc1b78e0b20b203fa070c8a300e2070c28680e12b9a305c3d28395177d038607088a300e20cdc4b486c50a5b41643bb40e1866e03ac03888a301c239c416c86170a1e1434151852d11d6002c6b18f1516de51c4ba088c68a5b05e429648ebaa16040419a8d791e2a3c7c324967c918f0fa412b886121e6539c868452da71214b2070ce7701d6010c07085712f35153602196bc81c303ac16c88a300e2038495589690d89038602185e900e20cdc73888b70a5a15c42bc83fb2a160404070854c916f099c99348a381e601c428281c3066e03ac73787b50d6e1e2c36d934d0ec2153c0bc8383075a362c5f08bad02763142362c50503863c7cb3e839517c114b6bb385950d8a43ba11fc0830a5901c60388629047e211e984883b8bd632a2408cd9f0c1209641288d472632337c12147c187e6011a3cec26711e908fe0388337047e18d4b188c7f0c9230fc78a88f50f33099c73847779e2a477c87888f504ce091c8bd423f80e22be411f4703848614ba11fc0710e061ddc3148457066e14bc2cb8d7f047d1dde03886350b9618a419b80eb07620eb43bd877708ad1dee3cc86088eef0b64aba92ab0486499c96b47038c5217a431186350d5a4d2a353cedd049a3b82304cdab28f50cd6aba8101002e259c10c40ffa5ea0bcc3bd407181fe0cdc0758071068604ac19a860880e303fc03895cf066e31ec3248f3b00f23052038c33700e20d0c5f246098c12)))) (q (q (ReplayFast.packedGroup 6 0x439440b90ea8b3f3e3c7f18fa71f963f842ef83db0c6219d225bceb90b260d9c241848b08b212dc0a588850f5a2174378859f0bb60fa487182571fbd16fe2d68ea6866b019c3064327958a1444576428f851e000413c80b715010a3e000828f014a09fa147c28f000209fc346856d066a397c3928729064e36ecaba8702864f215c72f899d25121e2c00087b9252606641938abd11c206cc1808787246217acae1433580020a3c3dc9293033209e42f383351b76202c297852d04ce29ca19ac001051e1a342b69559064f5d746a3428f80020cd46dd827f04f21a343df9293032e066404595750a5e14b413388e1051e373452a8327193e04041219321265e1e2c30180430b7e2c24b79468dafd209fa19ac33502062af4296433586de1a3419a95590f1334e46a3433586024c2417d84831a72351c470828d26420cd4487468d8bce1af456b868d122d1d968248f7d04a2420238cc7770a5d19ce339919c8b23273c564457183be165c35c84088967175c3748a0a80d3106c034434b9a461eec30c86131382102438c4187830e14b213ec2d92a7d08b68648f9b04a244b20dcd45b04f103ae25080c127a5019612b8fe4800b1ae42cb93f4800306e49848065045a06e42f493090b220014032800101d60d2c9ec84250ae2388c13e86250c0a09fc06289d9110d09f62c880eb00ca06e498493d903be4ae41a58005088a221c13e97250eca3f1c550427d84fa516c259457183be15c23a4c58d0bad0d2e3a4914c837303ac0dc87770b22001403293d9121e0bc473b8e23118d06e62c886eb000a019407588f5116e1e240ed8dbb0bd60bc416b8e97069610ac68486251c7a1814b2e81b914810d2e6d581b906963d4c7738f6f1bc63c9a1a5c34b024a421a1a5c3830546177445d8865107a0d2c4988def2ca64d1a1a5c34b024a4104182905a837323dc10f8f531dce3dbc0dc8f2691ef45548209167228606e62ee81b88f1303ac03280050b221bac47a87490f122fdcbdf963f04ae3ffc21d88868f130a8c3c448b7884a36ec45b8daa91eb0a8c79b920723d2177447a8fe92572096445d91dd10c20bc416b88cd241252d48cf48f5a57610ac21886250c0a47ba306ca55084248cc3068326916f367c12c8d488b2300143148847000a16442f486230c064d6c2dd891315ae172c03293d9110e4dcc56692b90e925e142594591800a18a4215806501d60a8c9ec87770b221d243c4c27f018a1e2445b8f6d22ca48f42f29754916f095c2ef8ed12eaa3ed23c4cf01221644c485985dd2c71164687691e9229a4fa20c1c66711e5001600287bb000e246c032800101d6187c30c8d230cf608cc0c1930927b210942cb863d031a164475182fd2b261d2a119c77727b2243c9b682f11cee16420c1c00501d6001c48d8d230c32184c30f87bb00ca0004151878924ee36ec00586d7030648c421386db0e32165c178890e830708cc0c1890c8467001c48d8d230b9e1864309861f268a08ca36bcf3723d21b5c47a47898b9e001c45b93d9110e1d245848ad5158212c44e84183a63635340928251209500160029309000e019400080eb24ee17ac00688f70eee4db49b1890d08ae1e249b7818326920d246214183a3f63fa490380c7030523de0328005261236ec2f580eb11ee189c3029231036623d247bc065000a4c246dd80eb085623d447b890b121a087c0268d9f1b5609448c79189018e5bc2487c90f123e4654126922a923f09641289182921f3f1480e824f1fe924367b68ed104a23c72485d13d22ca09447da48f781d6019400293091b7610ac47a86150bd619ec33e8007123609e44709559092e580a47ad277004a0034335800105463cdc8fd8fe9240e47a483680c704b209441f685dd0b1e47748bc886105e20b5c86a88cd2412467c2c588af180a52d2002c065000a08b63bb93d8800b0194116800504f2001c2dd888728b64ae40d9874913a500160758065045a001c00082a32f5a22dc9ec8425110e39440d988e12ab23d74b1f8bf714aa12243028257000a367c0ba81d091e7030c13a48eb93b60d1c4e648b79e6e43b48a691e927d21b5e21d91fa845b019407592b90e92001c48d867d0cf6186c30a86d70b764f644438425070609e44708af9120a125caf6822d264212142a793468daf185430d867b0cfa03ac03292b9000e246c22b827911c2295424b92e904ea4c8424195588dab50142eb433784ea09e2032c6d724ee0034984833700ca03ac1b786d526da1ddc31a87898bd64d8c95586e72f8e0b5c2c583dd028e556236ac3370c6a019433d867d06de1b5c93b8025001e0034984833701d6137452a86d528ce115c20988e10f1219540a38cdc8f13519c21581e707ba19541f582d70912120c42d86b50f22222ca5e8fe7240609448bb46d58cf619f493b800d0bd64c2436a87890f3b001c48d85cf0dbe383c12146d58cfa0dbc93b800d26121854302858d0daa516c7a7814717f51dde13382788daf1b5c19b86350eee1e74451ca5511c1204621f81b28e5b186c003891b0c2a175c408899d0e5a0ee2408c67b0cfa001c48d8dd911c11b5e032867b0cfa0dbc19b8007123639c475c94670c6a186c30a88110dae1b8c2eb8e0f0d324c8427b84451067120c32a4811a8ce185430d842b0c6a06d4738836f0cd6173c31f863d0b161b9c45b844b088a) (ReplayFast.packedGroup 6 0x1efc1ca86270a4618142c68a55083a35f46b7825104b2359486a8d6a883b5d8c5dd8c031b8a2dc21cac007072a001205dc237000e0014000841d0a02148c52a852d09020e0c05d8ac0890335f4b25857b04ae274403a8ec4883b001c1cac515090108de20e85eb03e2003c0028001091215843df8007123619ec1b7827910b208dcbd685230b3e18b211bc5eb0f7e5c7c33d836f03e2122413c800d000a168c08184832842001c48d86150892516c1b38d51028e12cc1ca8497061208da20ec001091200142d184830cf60dbc13c860d2f5a148c31688f328b6030c20e93212c5e13b40bf83770e5d18b624483671aa2524c13a460d84f21124a2d860986ce39c22efc4e910dd16fe2168ee28b3f26f40c8841d0a2a189a2c8cbff1ce112ce3df80071236171c2e797ad2d2a12ca2bbcc0f140212ac613425b86e6096a2b8ca2f01522742284c4831bdd000600080050dfe19ec3dd800712360dbc0d382790a1214fe74b8fc7099606840cc81a9133618f4176450980021864003891b0c2619ec00286ff06de07d465385090202040c1da852c8a13000413c867b0f76001437f836f034e001c48d8ca70e1614242b8853f24ee003486a88f3028e37ba29fc001000a15c437f8619000e246c33d861306de07d465387bb0e16069c28483b904f214fc6f745718f7619ec385800712361bfc653836f034e142413c861f0ae249dc00690d511e6051c4be8a688ae31bfc30c8007123619ec309836f03ea329c3dd870b034e14241dc82790c3e14fc7388eb9264209a42bb453f8cf6001c48d86ff194e1c2c30f87bb0912120c0bc93211416147c17e88f313362f6c3a54509822649dc6dd800f1ae5044e34d8112896f3984aa5444b97fe4f621faca27178502ee2bd8ef500e601e44f289e91c8e27fa000c0bb0a4e00021c0c9d30b210dfe7f8917f04a2485a1b5c48319ca0e2c1bf4237a3be3a647ee40bb81760014451852081770dbc00284490c36185433e867b08560dac003891b017649dc0f78dbb001a003c01282a30a4209e448282370706567c16b83f504ea068c0d486970bae18b45d481e714d21ad42f083d703b21a1c1f7885b10c220ac45f88cd08960e0439b86aa889712dc366819e8703122424181471be6153c3c8838102ae112c493893503fa40e21fac38309ba19f433d800712360fec86a84830b161b2427484b71c0108de13c8a5506de186c30a867d0cf60f74003891b07f61e7424185d7046e0a8417d86a107ea47fc8ec82591fc912de4f59637033d112e499890920d502ee00284490c3618542158279120a0014290836f0cfa19ec1b58007089639c41b7891b07f6120c05d444b9ce219f433d8007123619ac22583fb8c7e028467486e287eb27ac0cf81c10de9029e05386c50f550db62ee958307d90dae280800486d33a5c080434b9c2e175c4de8b94864f2b942848aec85bf310c1a1834917d10a3e2e684d2846716e4a814187868635c2089c2f929d20c02080c65f15362a1207fd34505ea4c82002c0050bd24c241b7828f000204043de8dd3265a35ec13c827f0332066c08980ff1a360fd2089c6130bd2319c297852d04ce15c40c38fc7031a2a6c1808a84800b001414780010202374c13f867b0c26044c081959f24ee523400586db0696109c9188bfa822704040008dd304fe19ec996819b033235ec002827904ba111c14787bd01fe269c6e58d1b154639c4133811281ff09fc309867b04f2097422383bb0772348c4bb823727ea08cc304836a800b0c9c081827906de04040008dd3265a09fc0cc819b0c2603fc002948d0dba2a8a002c25d088e001416f85d326d903fe0808327020600046bd80ff1b761e221a5c27904ba111c1b787bd1ba64cb4241827f0336348c31d863f1cca4fd2193c00102020c9c13c932d033214bc29682671f8e37ba193c27904ba111c1b781010002374c13f867b0a5e120c31f834a851f040430f8001170209fa12fca630152281212dc63d0e69052e1528c5e8203000413c810104fe073c05b85be8203000413c836f051e1efc33d9293033604040a592770bd600349b1862704ea43542c6414b8202052c40e8eef1ce220449ec414b84b65564000827904ce052c12dc10100021efc9498199032e4c3413c836f051e346c1dd83b904b639c41b488e084b753e468d97e92a0615843df9293033219ac13383651c960db419093410b16238437484f91d724ae42dd836709160c9ca388f1516de00cc12b843926fa097a080c25b1b76040400087bf261a001c5028a630152367a12dc10104b65564738425b82025564080800104f2099c0a5c7bf261a001c089ca0515a2298c05494708203185430d80010f7e4a4c0cb930d2fd219ec003827904ba111c14783831a3615841dd83b91c1e1e2c08081e3261236ec29f8367090608a411b872d2652116436b89510226488442a884f109620840a5825b0152142453841018c3600043df867b04f209742238615261a0a3c68d83b91c1e1e2c94981970202192c4708e708203186c00087bf0cf609e412e84470c2a4c341478d1b0772383c364835907760a8c1b7885f2fd21584215866b07060d941338e4b046e1cb42eb89bd257219fc2e689512442214442a88e7109612dc2dd804307f6112c08080d50bbe167c8d091511e76480c9b291f08b3f095c2cf45dfa14e)) (q (ReplayFast.packedGroup 6 0x5ec10185e7037a1ac44ae420385fa3854667417b80ba57e40038ad70c6a540c67193d8807b57e402e803d10ae248c2b3856100e20dbca5b80d1019e120c6c8846b0a7a05fc0bd80831b6e53ec1a1852c82f7001c314863500fe250a0a2c07f041100f61b780d1019e248ca5b84830a7a0b74234846b10ae05145bf80e7004600f42124145abf2090c52140e1924652dc29d848280e30fe41f4836f037252dc06880cf000e01740388aa901c2016c9cb8d630c0e51140a284890ae605ec6f3831b076a2bdc73b8abd0c6a21ca0bdc0071d520ae46e08246828b4f5c137860703ba001c2f3840926b50386070817b0302379c4b78405028a153c176820304c90bb615c82ed157a1d8c52942ed800e3f1c080883d1b82151a0b8c369157905260038e7d199903860a4827901c21224241875d02e2552c1da93172a3103860a480e08287388cb5d40e1800e120caa582750f26388c56b8abd2d7638d495d407180ba0fa4a5b80d128ca09e4afc80712c064f62038c3e906de57e41fc94b701a2033c038805b272e358c303826f288a14bc12e8447091205c4176863505fa1ae40de863b090501c60dc83e906de57e4068946507f20524a5b80cf00e212241d881712c0609d49fa82650036050c17e8e23000e2b5c070414381a2033c0038d5705b61b9474b882880e351940a18de712de0c0417b85e72b6e1a4c03843e986de2662116d1e9233645248f191e715e64d4a10dc483125e28dc48b8bc10ac60fa442d8861111623341168aff04361decad4916304ae3eca3bdcfa5228a094489b422d8ef632e411649b9ac56342423d4999933209e412e844701a2033c0d6803b037252dc2418991137258ac1c58306937300ec13c825d088e52dc241927700fa008c4dac0a10a5d2696264940309ed266601d80d1019e06b4a5b94ed091126460038d0908da01f4011498d9eee3e1c1258f7280f7207403d8bc09217070c0e08bd09053020c4654331800e20a4198890b170a2dca485c00706622e4c4858b789313507442b49839fde095c905490981120012459c1a7062622ca402c68b121207f44024979856e58024b7c57303010e4e17283929207068c48149699ed610047694967862e0852243d321090d256631e8240929b144461d494b873629624a4c1cb22f910166f3840486e30c441b8817e91135e94444425b8996096c0d3493d82be400249cd6c70fa924ae38588f395ae508a2a3cd2511e50cee4958bf0848b027c2a3833a813b027419d863d048924d691f8f710862491a058c0b10c1924c657a92aa925f38a4977492d8bda0632495cbdf09522fd2490cc252da91f4612c8ef68a8f151c23c45c384de36e21b8c09d06e21f442e1437ba50a0dea48fc43121191c86a5f9230854f0a9c390491797824f64217856292234f2c13a81832de91f362f087cc81db03b404f8543262124361428628921712945c1437b86f6175a13bc27701a5240e0d480f101790e567078394920319f450546958d2a162a064c18f01911186039846083af075cb9b47f380e6089c3f9813488e311c480048f780663aea47ad44519e923ce59188f916a123ae209856a919f3e6480c82cb1f050f1e1e38b48918f10047b44789937a1e2471b40a381465b1a45bc65d2f2922961aa80008c4309d4310874c8a37146ca4647d7882a2b321f0c44307c11e1e30c87d686eb0dd45c345558aaa1e1a451c7a72e8d221e08a8e8084e318e413847a58f4a335a09fc2b7027d21be2f38cc690bf06ec62848238c7233f23ebc7bb10451e1e0e088a4882f1ed43eb43a388765bc21bac34716cd0b2620b8786814706840d480a2858b06240d342bf9df6060a15dc66701860dd2123c2bb048e503a138c2712d3d091e12982471f850aee7cc90c7049a43e208bc5c90dc2045a15cc2bf05720aec680902885770af415d9036857f0e8c16290f30592409a15cc2bf05720b04841483d81ce0a62410cf6908023b4240bd2e926de09d2408cea509ed00d6408802f006a3e62408d03100623e0a3d5c0e515b91e760b9816d05b91e2634c84f68f0f02f425043c7878e0a623b0c023017a3782216c19b252506be0d78761085a10ec6614761835e395c6654731a0ea049c79f472f8d9e1b5a396c73106f90e4e1698b7e870f139c26b4329a05604144a680e306510dd61ba833b02fd05d65248387172e0d641c98a48817b02f46a5416f82ea05bc0bf470380e6287236bc7a9119e38ba36ac9ef143a0e7c4e240a38146250a362d50106a9085e93382171bb10dd60bf83750b851a6e7c880c721f11a5e2e6932e870f0e1c5e4468d958a01cc4fb467f86aa19d695186348cbf24441aa462d95d222f455a460da8b6499c0c1459fa1fe40a40b08f9086e70d0c1a48bde855f18f41b982af0e9515ee37f800712360ee429fc67b194d14265229735149513b67508498805b00dc0168ee08967253c3b044818c0a126223bc0991201107617a86d4872b038c31540bb802a381a000c0bb000a1bfc20e8001000e246c33d8ca70f7e0dbc13c858b072a11dc28493210c76240a23bc007123614fa20ec0bb000e246c00286ff06de162c0008517110219ec653861f04f200142808001072a26dc23b8d0315a10e5624193210c7623cc3164187830e23aa11bd70915c902ee16f80bb0bd607c40068237000e0dbc00285010002) (q (ReplayFast.packedGroup 6 0xc0c11743f98bce53c21f4c43d27d10f3e314936300010f2e2f1802b058208840f543a58bd20e8e222818c873f113404443118622437c7ed825723a50dde38b94ca86d7007413f43118bd657e4795831123460494abb905e86d3007494a433d809a0e8a198d30900010c4618881028647113c266431185c646d47ed825923a50c1e2f58605089250fa176c01d01110b7616e83a5073e2a1a16eca2b073228b2145c28b120d0b162f3870b0436540a15dc3ef117623da153c0bd0edd09964ae9704848f0d5cb418354833b06940ce42458eae1d4435b858d0c4508b642b89af1a85086e3ab87510b721d22108cd3b04320002104c7ad0de1080e50284b1186d06ae0039363030b0224000417b80ea27420a4c6b70a450516a5793410e461d7a0a1c70f1b5104be7948f230e863caa041c00712361c046558ca70769016602c8082825b14344ba40d1800e0222067c68701b2357a051c343078902763858908810f043c2838b7a810714542098c9b085a128203fc0af24b2124c3ef407d8f5e12a49d18c4a80b3104c3c287930a2a599a01ec959034d007602e803d1546016400e844d2c1e04bc20f80870076001c98185e70c52341c26e8605296e01c495d8d6d185e3802038ce1b17f5016601e801d089a583c097841f010e00ec00386292606179c4468d0709ba1814a5b80cf06de016472987b504f2499c00381830162392c08092bb00e213cc70095cf1d0e01f421c80a321c501f660b97bd166101c656f852c80b300742268007296e120c53092670c521814b0780d12c5e0164003801d089a18a438886052c5e52dc2418a612c1e04bc36d80d12b8e027435640598796060c058879506ee571a01ec01d089a583c097841f010e00ec00393030bce223431486db1a121e3cb1590c1296e03441e48cb114aa046c95586670ed2358cae3803d091201643888795057638141804059a5564a8c72995d90f6a3854746852e807b1b6c23c82450a861c4468f401d803a034402c807d265a050c6ea805d028657e403f82a3003a24dc068805900fa4cb406780070f2e5b1c08a88f5034200f42f38083159a01c4b1588d7060e0a9a038c07d0e0a1b6c02c8797003a24dc705859700e100f603e80592d8e042cafc807f054623d401e805d003a0344996806b000e388c339925f11da5cec48596f7079a21443f8881b025a089c1658982828757e401e805900ba4ae203fc01d01a2016403e932d007a033c003805d00fe39c472d849d163e3ae203fc05d003a24dc02c807d007a033c03f8eb900b20074068807d265a001cbd240a39e123f7a03fc663094101f601e8059000e01f42de807f00ba21ca03fc07d0bce0dbcafc80071226172c01e8059003a017413c852d1ce2394432a80d1019e0fe46998ce3077206b411a830680fb0074003935b2d76033c02c803d0c5201fcafc80a30d5a396c13c805d0c46180c56b8913159a0dbc03e842b296e0344035852d07061954a4283f91a661e7c1dd83b9054608d41b280232d420f946208ad30f3630c411683cf0c9e44341eb85e52bea214447e81d310b6218c40d82570c8620ac1128fe7100a3f2a051c00726b65aec01e8059003a52dc003805d0d5a481c8fd8fe923d247bc72d8d2c807b0074aac801d00b20344996803d1baa51146f7403d8656016401e8e2311da0344996801d000e57e42128383111100f61958059003a034400395f91bde00f4aac94450dba4cb46ea93d9084a4e2416d832281071a440418dd480e3016403f8e0b1416028a02cc07108aa58ac00386290dfe1c441b7805901c257e4b2c8e7081c34354162407180b2001c22a8d09003a18a438594b72bf20dbcb2c818501a258ac860803d03d2389c03d4059abf2001c22a8d09003a18a438596592c5614b46f7803d0a5e0be41468242807b2c84558833d1515007600381b9003a1154314870b0e2200f4a5b84831cc205ea01ec01d000e115431486ff2cb23424b1581b9296e051c70382110a3e016458d84ff111a06ac3ca892104d639c4198881c803b52dc241803d124601c41b781b901a205ec00e80e102864cb430b81451f5615e20a2cd8d0df61c145054143837200f4aa5817b01c205140a193eb0c6a243a0a1c1b9007a552c0bd80e1028a001c56b807f003a01f42e5847b0036136c491807107d252dc2bc9503290a017416f878106d60c248ed91dd23c241848eb91d509be37fa070c1b9007a552cafc80e100ba039e16f8e7081c30384afc81b9007a00740bd892300e20dbc06880cf000e4cb430e861701ce006c236809f1c161b646c6817f119618742bc86a90eb626bc34f83110285039e068932d037200f40bd807d003a01fcaa5836f07d252dc06795db08f62b2c0118285037a1c1c1f280e7272e3e7c22585910292086a070c1b9007a05ec00e892300e20dbc06880e1265a080a00ec5d1003a11ea101c6170c3a5b1c04180e911361b6ca2280070af21d6c66c834f028505ee00389b8828b215c07096c7010603a4068932d124600f4038807f0c3a185c4c885d70af21c8c20b40e1837200f40038ad70b9611ec00d84d9037200f4aa580cf134a09e201ec923007a13c42358535010613e407084f6807b52dc01e848281c3001c3148ad71226051201ec36f01a2033c491853d02fe0b7401e95f901c2159c2b0807107d201741dd898904f2) (ReplayFast.packedGroup 6 0x120c9908175121d0df694e837c82eb0a8c0ba81270fb512ee6f38938847317ac0f8800d06de57e411c871704fe12ec22b814724ea243225dc8ed08ae287a11cc239097512fe40088ef2ced12ee31485eb26b657e41aa8e9f0a4220ea1fbcec304b23ca21c8cf4d024e48b21bcc5db0bc2485a14dc71d06f108e60aa85eb2bf20b8c16881db0472172c56b86232ace4d6c314845709125c7c2d0856106aa38fc6ec81a9260e1f5c1b3837884731c5c6e9827e82ab055404f8482834b043c3f941a391f20a6a0aac1a30bd657e40aa85c90b9e0e2c250865b143e188c38b845682ab57e42f581a50912120c29e81a303b62b34aed8147050a0e2c2e3862708ae18dc171954b05a24a141aa85ef0346065c0aa823914a106ee0dd95108103007404042878f9a4152100d01f060e402a001c20100060bac174833d05a20a8c84d905d0d0e0a1c25d908907ee1bac1c882ed1dd50fde174800307ee423c2f5828726c6410c02a86270be6080484d84bb211210bc175833d0bc23e1c690885b0f8a103c26e96d089770a1c26643f7850e0bac174833d00060b4482e86870402426c2f582a30c0a14e43138eeb0dd60e442669088872310f4bc7428785d60ba419e800305a2417434382e32102080484d82a307ee187c25d908f0b7614e48448eeb17a6216c430882b119a124c25f830307220a1a25fc61f06a912ee1fe82eb05c60fdc6a9800305d24204100833d097601741008456897710aca5b8eeb212a19ac84d84bb213e5fa425f44bba68611f47c39093018e024c2468097110612ea1fbc42b05d60ba419e800305a2417434382a307ee1bac02e8eeb2f1e4c2484444bf8e8a165463f43f788560ba400182d10402426c2f582eb067a0b8c1518ad726b6188c82185f30c0a423c1fb8eeb296e422484a85e1097e34847c344bf885641749a9909900aa0cf4343908110b621843e288cd071a103c355909309ba1d14a56909e87ef08040358846857717ac022844f07ed0806174800304020c8c8444201860e0da417482010b7e10ec48f420185d2000c17583070bd60b8c1688f8705460da419e85e1057621744428861119a216c3e2805707ce1c5c280832b1dd641748408d59211e425406381d90d0e013c100935b0c46410c30181fd2ab64b0432884bf2e4a5de225fc10f212a3bac06385e10576217444284bf221e1cbc4f944bf897e140c51442018e2e1404195866b000e12ec25f8a05091e164c0e184890a42153c26e840f0bf20804352873f0e7622c22dfc5bf1dc91cb62ed86ab26ea4c5238ed321146e2dfc6cd470f8c222dfc9904645887622ea120c0c720f507f61ec89b2805b4c2483a400385d60ba419e82e305a20a8c387871d20a61ddc984903b20ea57e493b85eb1dc200b47be800d03121cb4121824106b2097483d868707ae07642ed80c708760fb4695885b10560a1c0fe88bf0c8a000a396cf7d1a82171c31e82850c46001c83d8d8f018e281238ec2e904b24c247bf825905d60ba419e82d10e3a1a1c7bc471d85d209641688f7924ee003417482590e1e1ddc7ba871d05d60cf43a185db05461aac00188dd0bfa218c7c08bd3060e3e1238ec25905d257e475d400387ae176c35588d911ba5434431800307e11c3e17482e30e0f1d9412782591eed1c167758f291ee2249c7aa46fb801a006cb158b4e8de312a4b1346e5838601f22eacebd0fa23c121e4c3c90dce0ab226dcd9710ce00340078e8a8593202440687c5119a10442da88fe84cb18e426d41df83be0992051c1c10145006600c82c88aa317542a842af8f020aba1f0c5e907c11a2e3dc868a878f1e4c1e346df80be331236cc01d2dd102ce00e80b28a7311346764239879208e2211c4230afd125e32e849687f7077c1fd4409a72214e2194c5e70811085e0ee82168023004419445df8bbe3792276c75909d91ae63858232883b215c20e42c980160b2235bc8570e5915462e485508d631814a3042af8f1a0aba259c85709651ab6ad98dd111d91aa632d8c0a8c83175c23486408d171c9cb8b460f96662cbc59a84ab0c1d0f0e1e187a10da21dfa339c04324e50e5e5d3914685bb0b7455f8a99072e28d2279c1cb016e13ca334c36b0009198e3248c5c8c2f118c24245bda6120bf22c8c44f0009158e062948513b10cf630b85bd2116164485085631dda425c3bb8f89208a031c19e45bda1423e249848257206d164685085631dda198c839821f208a16442de4663a142158c7768663208a087481b85eb1f1254a412c90828cc709e41338617a09e164485045d1920218da2dec777209d165e3ca82850009158e2b195f9206d158e2b190a08b2309447c4456384ae3e2228bc5172d8d154636f8da48a8f1c742a889868a87277c25384b1168d05f60d1819b02f9025e94087c5009e123404b840c864b06a41928dd680c34f2c0c18061122114feac580008a77311451944f984fe09e432e827481f700dc07d930b256113ce00e80d289e3073c24ec01d04ed09c624d82710939137e37f853e89b709ac33444938bc21aaa23bc93d211111b6236825704aa3ea20a6c14d09b111b68a982531f6d11ae3459204889717ac98f411d823a11da152c78b0f060a944b343c78f060c4c1e343458f5a0d14a9044398a1e558a216c8570d6e33da20fc07903821ec456144058036003411a874c845f))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1bc8cbb197a03640ec832b1e3218cc95380fb10b621840db882b117e233449989790d5604341ae835b0e7a058c128816a82c71b4c3fd87f71072230c2fb830c82ab035c09780d509ea000c05580d92bf20bac15181551eae177476b815f01f5055606b80ab05461a1c2ed874302aa2364355415581ae04bc06a84f5015657e4001882b12f2055412c8ec882ab1d0c1c78a5e81af04bc06a84f5015657e400182e305d63dc47a58f5501ae0f543f38861254d035617195f901aa3d2c215812f00060b4417582e901ae4d0c38240d782be3b5206ac12f26860bacafc82e301aa3d34055842b00060b4417482a31e7e1f6c4aa86eb10b620ac499830306a9035621580ab025e57e400182a301ae1a1c2ed874302aa4d0c06a8ec882ab00dc14340d7800602ac06c812f2bf20bac1518ed702be4d0c7ab85dd01f50356017815f019d02aeafc82e305a202ac1fb8f22815704bc16880ab085613d406a843b087e10d48dd8307236d035616880ab025e10ac27a80d52372471c21883072381035621e91b8815704bc9a180ab033a0b4417181628157000c16882eb062206742f595f905c60a8c19580d50156035c18381a481af37746ef80290bb60fbc42d87c507ce469c02792c1081653148a086530b6a17e4ba582870dd61cf439c9363118a140422b40ab80060b441758311005206742ed83ef10b603543e282a30e860a1c2da80ab298a09647e840ab8546000c16882eb062206743a193770dd600a42ed83ef10c223342f586050155035616882eb0622000c014819d0bb60fbc43088cd0bd60a8c06a860501ae1d0c9bb86eb0157188c33580aa81af035418382d100060b8c0d240d58006049c2c382d105d60c440018029033a0a8c19580d501ae1d0c0af93770d9e05541688fd282ab1d0c14386830bb60fbc43088cd015619bc3368cf91189035e06a858705a20bac1888003005206742ed83ef10c2233442d87c505c60a8c1958ddd234e013c06b91ad2f0655bc270873d0e7223142fa91ab091e103206bc2d105d6000c0ce83e7025e57e417182a302aa3f348d891ab12fe09448d4916d0a6a184206ac4dd000600a40ce82d105d60c4417182a30656035c8d782d105d60c44001819d0bb60a8c69780d500520fbc43287eb254a04bc1718717235a298c99584d50a42284456b40d78bb634bc06b83ef10ca1fac95288490e864ddc14386cf09c61a0c44b88951082238c37b87ad049e0d8c1d4419d85a20bac188812f2bf2000c17182e905460cac8d98f291bee37ec01481db239a0aec1838717237a38b48e185e107de013c42d88650f8a1fac11b840f09ba49dc0078fd9033a53848e582390ece47440c0874514d508e66fc85fb26561a5456b42378b6a17e42fa974b050e1e8439d88c483b7000cafc82d1024e3ca2022c045025e49fa04ac4dd1475012e49381b7105625e409d893301b2076401b83d7024e076c1b084bf009602543e141db9d6a210a0d7c13b293a1ffc71588fb0122012c0ca40ab963a0db2036c7430d0e1aac46c882b071e25e2004c7dd001201b4055419da366057c7ec4163a34a09647e7415582c2058c11b8ff11ff23fdc91c8fcc825f04bc26681550bd618140978627069a06bc00381db159e120c990926704f213e430696ee825f000cafc8155088a08dc24182a305d20bac16882e308560c1c0978391035e187c33586050bd6076c1aa83031aaa08e46c793451b2606742458413092a0dec31a8f47244a484c91580c70e350dee3df8e0f264108e615182371aaa08e4398812707d62aac7914239a3060944915412f82aa111417581af05c6181418385eb2bf2000c16881db1aa60a8c2448483025e2dfc1bd934517ae2d940cb85ad0af104be11b8d530c3e10ac003830902ae50841aa83031a3a0e2411c829b025e473479387430e0504be2878127025e321214dc68725fd08de017823684730c4406c8cd3247e08b612c9002835f055430283070bd657e400182e305a20bac17482a30c461894375822d0856111413f8949144a06bc35b8308835f0e443ed81af0e62484a0d7c02925921a1c0d2c127235d067624180a11b42051c34f417589fa18d20aad3090bd657e400182e305a20bac17481db02aa08e40ba81a508565eb4a7c8627033a5c7c3df8489090606bc2b0858d05361cd211bc029006e3b220d2c4bb06fa076c17482eb05a20b8c00195f90bd6055411c8175000e078c19584732e3e1224241856108b2069456289f71836304c9e388a1103601cc11341a588b2140400381e3065614540d241b1821e06c20d2c157036e15440d28ab515da34c411b41a58a7a16840d28c6e8b430d140dd86cf10aa31a472c8c708aa3286c36a8a152e1227ba29ecbe917c2399c5f5447382ae122424185271aa618542bc84730a4112ee1be850103b60ba417582d105c6000cafc8155047205d40ce942114b214545268a7914e228c40e086cf068906761be81db05d20bac16882e3000657e42f58155047205d42938d530c2a1484244848308e615e40ce835516361b9c25d86990b1512ee2f581db0ba2175a239c4690aa2175a1bec1db05d20bac16882e3000657e42f58155047205d40f1923108ae001c1958355288a34d40858de72da2296456289f7036e1fca0bac32b0e2e0df4918842d0c3e1bac244854f02ea15bc25d847282eb) (ReplayFast.packedGroup 6 0x43c3d985052af5057617f800305f503ae00193b28137516c51b827080ab196ca2d80ea805b3df4840802d04ae40a2016c02d2102026c770805500b6358c0ae405581363b84afc903b034a41dc2fe8055033a40a40d7885b0f8a103c26e907b071a41e40ed809b06d23b820edd07f256641f426b908104961c7482441af80720fb484041a581363b84029839e833b026c770815588560bb204dc1552102026c3bb87068137026c814903b0012067410f9060833b40ec02690811efa0904b78403d86de358c1338015054a00f204dc09b2101058e6a98bfd1a79057e1b78c0a82bb41241288f7c82ab10ec83d40c58bd21814222862480a741ec84080532052026e12b8f7c80a7014c00e8ee108560314840930920ea3df412890490eee40ec026815d2de1014e840805301363df412b90290be2562a04dc053000e03148408ee102aa17a4b2c931f20c240ec02693090c521894814870b0c0a0cf483b84350135055600385e9263e17a400393092daa18a4312800517421c4c302856280a7420483a85dd02aa00747708007018a3df41289049271240ec029804d20521f640aec21f001241820aad07508760074770414986860b72064c0750fea1f8c064944e828b0dbc3c5878d0e4a1c8c3a985e70bae1c2c60593630c0a148c43784ff03565d140a284cd05ed04fe1b78d1b0f7e2e443938e6108d2052435d89970dc504be32d86b11cb9048634280db19f5045e0038a7714f228c41a487a9149a0704051885111ce5c6c538811714ea048437b877926ba2e2c0038a771a66192453d412194620d240038a770f52028c42888e72e3629c40e085010a2252146998a59193629ec536864f023f19249ae411794f228c41a4800714ee1ea452680a310a2239cb8d8a710a1e12bc254811727e629645368a6306ae28fc20980b92e5224c208bc3470a1e070c2c9800714ee01f4a03956314da296465080b90ede298c00984632a3903ee4d595c481af11f426d40d589ce05a2055c1dd12ae197408b8c9c811f0aaca5a406f80b601b600e93568097000c0f9404580062aa2014c0792ec500260818003825e4d0c00480450096000c0478029015603640ec812f05c60b4417482a308ee4004036870f0eee48dc8ab83db01260134a7b406da31609342384009808a17ac004804b0006023c01480ab2bf20a8c1f3806f00da001c048c07500f22752037c5e1102901b621586250c52181438b965e808b012c00480ab0006023c3a185db00520a8c03680ce8013012c175804520420024126919680130114175812f00de0aec91f83d7060e491cafc89350006012c810815f011e00a405580d903b20b8c168870f2496024c3bb800924a645a4438838c808b0b8c02282d1025e1c3c0484045808a01bc280804b0006023c01482eb01221ddc11682592032403c7dc843b07da216cbc8820081230bac025824f04b23f22037c09100de012c09782eb268608b2048c06f025e0bac9a1923e80df000c04782eb00de049c92b406f811e0bac037843d08764942037c08f0006049c17580030156012c2ee80d9054634bc0af901e80970b8c175804b245e011490c812f2bf2000c1688ff907220c1c90f922904a225fc8c3870f2445012eafc82e3008a01bc689806f05460b8c00180ab011e035c02283790242012c1fe80d5242101be17182a3000604bc055808f01ae01141bc8121009601bc168870f06fd01be15182e3000602ac04780d7008a0de4090804b00de00a406c81d9241e0f6c049800910fe3464048920d091a4842048c04505c60a8c00180ab011e035c1bc81210096483c06c806f005207641ed8093001221fc68c86870c62201c32988df1c3e0ff418392130d5652d497f94f70e721bb41e1804d0bfd01be02282a305c6000c09780ab011e035c1bc812100961a1c01480d903b20b44037812724261aac46c8307241a0f6402782510f8645fc049870f241d01be00182e3008a0de415180ab00de2364a5a8883025e023c06b81210096049c909811f0e721cf439b8161242a05640ae8157060e483490886eb018e024413d89f48123484c70e8e1f0afe164c28a84b91866124424792dc80df0b8c02282a3000604bc055808f01ae0de4090804b024e484c0378717187501be00180ab105624cc36882e3008a0a8c04780d706f20484025812724261ce439e8e1d1c3e1a1c0ec832b060e20dc462920d0c5e07f2025c6870052036498a872d01f6216c430873d105623344998979296a01bc4a0804a80df0f5c03792af01224c72090c04501ae023c055800305c60a8c90b88af242e0f5c7188e3306f21a1c01480d9244e4a9c07d843b10b6048408f974b050e20ac3d081af12f1035e1718ff701ae0b8c4a0808f015604bcafc80030546049c91282bb060e4844689804a81af0b8c4a0808f015604bc00182a3024e3fd406b82bb1fe1035e21d804b8d0e00a414389552e961cf439c804b10b50356047812f05c610ac21f84f524260c1c906408f800602ac09795f905c60bac151832b01aa13d406b81551e9a32f465d83791e7e058c1148ec7006f00dc1eb868701b21cb498a80fb0e7a1ce442d8861036e056441588cd126625e4a5a810d27fa1b444218845108220e40ca88c9061a023c317813e82c757e409780d509ea0b8c0aa8f3f01ae0bac7a68003006e0a8c05586871d06)) (q (ReplayFast.packedGroup 6 0x18740fa4087800e01f40858087162631ec60b83430a1a22f4ab184a30a9e316461c86670b8a31d42a986ad14ed021e03e81c1068601f40858087160e305406293c1180d031660a9731109e236c42a8667018a306c5fd866710961ec42e2893b182604d4990811f264a252a09ac667127611642e28c130c1a04d460a95630a66519c1448ba2826b17142a786ad1ab9047e60a87fd11724c84394932514b22f144df8b3128ce0eb46a140c5873a51745fd85c51825021e003807d2e62214c468885511722144473881b0fe2042c03c841f025a36cc043822703ee2c4462b8c6b03c6079405b8b51023e31fc00e80c4823f060c2d28769264218fc7348729075a062c20b8c7c818b192478a86290e2e516c0628bf6821701f422382790686042c09a81c12e62214c468811f0362301c3278bfb27d6306c324972e83635cc442988d11b6630a4b98885311a236cc42888e70f624fac3318d0726ba316c3bc832d0ded047eb98885311a221443f881b1180e193c5fd93eb023e306a0d8cdb3010e314a09ac007182e070409a88510fe20cfc0438c6c826b0f34451839b19064edc53b410b800e199c24f945b07fa042c60b81c100f204d46368d0719025a243d69673078a2e3c42886e70236206c11281f7030616bc99041358382043c04385070fda1fc444a88510eda1392085d45b07fa073c333849f0f620cfc03086fb264218fc0e083e310a21fc444c827b0f7a042c09a96b5277611e209aca59010e29c2085c1c1039e1ef46e985ab0a02153c1e9810b18222cc49f093d116ea01acb928976821701e40438135169a042c4bb81b0867f001c6838628865b073c28085111a6616a460d854f073a19247268e9483871c34002418b982a2f2c5c64133ac62365203ec1c3088e2c0c09984f3157a2c8c526808b2b820e8402983bb076601f49f58bcc80fb29340db800717ce2fa43d496df17ca062cb838bcd02a64f1403e8bd8826702dc0038be7164613cc526808b2b820e8402983bb07661ca42788be502662efc19f97890cce4ca45e68dcb1b6e2e6c5b49707065a5be219fc00717ce2f943d787290f6a0e846598be3067e069c6e586db16d236dc9c5433f8f6a199433083df1cc22f32099c1b70a1a12bcb2488b50fe22ad403c833f0265070e278844707ca2fa458183f5000e2f9c5f281c3068e2f64bc493ae868f2f941fa8423179a199c0038be711da0ff41a38bbf08822ad21a3c66711da24ec23284150c3a0d1a211c66717ca108c0e5801d25e5108e0038be717d619240e18d390a8e2f342e28be287eb02dc0038be707ea2f946db81c30a1a2efc994837f17b25e245f5864f0db229342ab86490b390fd62808dd287cb1bac581827b000e2f9c3d486eb07ea25445f086cf05be4e7c1fe83e517ca516c5ec864f0dae2f3432493eb17d50f960038be70f524e7c1fe859328b60f921fac0b72652007454083e5800e2f9c5ec86eb2dbe1b945f243d995ca016456d41bb8a2a52120a2c70d028a1114ac386a102120f642b9875d08fa1d443ab885707ca001c72e83f5132e069c36483ff0656103420e81bb05291076a2f8c7c881b271453684ab14e906ee3d68a0f03750f6638685e9028a1114ac383d905ce23cc1fac67b06dd0f66242870d1b520aba1b7c8f302bf1edc0af42af8e3a14ba0a2d5870e1a17a4bd686270c5251cc32c86030f6e086c2c081a70ea614bc9908484827f0d941fa41098ada1ee420e87b90ada10342d58199032e0abc2d385e927d6246c9fc8485001a1c2c084813f028a0f64652410986de1be4a14810888172634128825720450ad684d8f8504ae40ca157c2b50ada102c2f493eb12361ee4206875f19de169c2d589a70c0e368c0cd8355261213e415782fc883b113c2d342b58bd210349f5891b0ada1ee43b3875f269a33bc2d58607134e2b62159cdcf056a0cf41598310856b0ad4731440da7d609fa1afc13b06bd102e2b687b9276e102c1d987290ebd102e2b6876686df0dbc354411d86de04721fdc36f0ba10fde1b7879c84370dbc10d42c586de0b12122c36f0489020e1b7808285170dbc14540e186de03821fac36f11650dc61b7837084b70dbc12d43ef86de170a1cac36f07290fb61b7869682df0dbc0b743eb86de177a1f2c36f1c750d2e1b7834a851f0dbc14743d986de13b2119c36f04650f5e1b786b887870dbc1fd42af86de0aba0a5c36f02950ea61b7859886530dbc194439f86de37921c8c36f08450e3e1b78e88871b0dbc754437f86de23921bec36f14150dee1b78caa86f30dbc411436d86de39521b1c36f0eb501461b7805086c30dbc6e1435d86de1bf21adc36f0e290d1e1b78d10860f0dbc44042ff86de216217bc36f0f290bd61b7874a85d70dbc31542e986de1732171c36f0b710b861b785b285bb0dbc2c642d186de162a15dc36f09950ab61b784c2850f0dbc1f2428586de0ab2138c36f050907d61b781f4837b0dbc0de41ad86de06b20d3c36f034d05fe1b7817e849f1f542838c6a849b0dbc6de4217ab86085a125c24b13da0fd2125c3f5096227c2120d4f92a0508e6170887c846f5474a3b957118f107fe0e081fe845b0dbc2cb421f8f163672100c65d05ea186c30a8d89083907ce172835706de0b943bb87010e260384006801180220d3a0edd7bf1ed906be0458052834b1acc35d85d6833b) (q (ReplayFast.packedGroup 6 0x4c94568408d95a2001c5758ae903824ef442a88b9025a2b1442988d10f62023456d95a12e21023605b86d914622ba499493c329f626fc573408795d207040038aeb0f621cdc1ce88a30c9221540e488b915b604b40798ac480a701f400981c1000e2bac5418087158a023442a884b01462bbc0598a3115a25ad43de8052816719241ce80b315b61da422c93c715ce56ec56840b38c9e12949ef40a3a7d62b42046c8a32bf62bbc9db8a3080a707040038aeb0f622bb416f85112e62214442988e711a22b4437b93eb0ef2014a043c07d002607040038aeb0f622e0457682df2e62214442988e711a25c6c57283d90376193c3dc805381de5cba009c07d011a13c40098053162231fc1a183e30c92214c468808718ae193cb974087803a1da43338459010e56cc53a408786860f8c42a884b18fe4f1c63985c5186d014e009807d010e023427881c10f62028c029839b016609e4079c84f11b64ca407a8f1f28d651749e18f10816701f404680530026028c42988d1109e236c42a88b90166500462e8343278102ce254866318ba1e8c3ba972e80a7004c03e8087011a13c407980f7016e014c05940f7962e2c341ce82c681e7004c046808700fa09e405184f103821ec499480f301e9028e3d880a281eb007442a88b90b3603d4ad9840281eb02dc36c93c3046d03ce0628d8a816702dc07980f501664ca407b839d27624b4418a85c528d503de78f8bf8816702cc0e480c514d903d605b864d0cce014c059941701e7192436c8a7a8167031469c405389521b645364013811a021c00e84470166031407989af045a014c25480131472199c5364013811a03cc02984a90166021c00e8447135e08b4009861d0f6a01f4278839b277e21543fe80f5161a2c2c57e89a11cc22f1458740f580261ed4003895d0cce1abc6e097a5178a398462a40538166021c00e8447135e08b40098103018a022c30e807d09e22c4453a874f16a225741cd81e501f2014c81383b3069e09ac13796c881e702cc043801d088e03cc4d7822c81e7023403e834303821fba062c1cb093902ce00e83af00fa0b7c0038087011a13c40e0840910a6234442a87fd10a2239c40d87370f62007405980c501e603d4280800506aa0d5cbe386e702364d2c2878a7518ae0e6c327867101ee1d9c19783ad03ee2ec411282230276049c12b816681ef1404002800725a903d603e8007010e007404684f10e6e0b7c0e0840910a2239c42988d1018a03cc05988551172206c3d894510cee38bcb0886a1022e1de436586cd0ce2191c32195b5194203d44d486f1132503d607a88c1117e49f446c86ab03ca55e4106822281eb074c0ea822281e70b7c0e087b127fe1484a288e2f000a1de436786cb0d9a0d5c338899f13460a8c32386432589031603e82df010e0234278801d162a31f461d80c50a4218d40029563117a0d5cab084a90026171462d40c598fa4ca49e08c5a816701f416f8087011a13c400e854f04ee5c945128279033602cc63e956311f2140431a86792f9d02ce2a782df000e0704204884d107e2154425885111ce007405984dd2652068cbd280c5022e159c1cd80f30a02143c0028c730cfe091c2608141176103ce3d8956328a238bcb0883d3026231cc3b98b8d16a20564298968311260d7c5d840c58a9e0b7c0e087b1000e068cbd281170ace0e6c580813d087231ca059d3ff2ac638bc3678c6a811b00740038b13016e2a040038b13016e01f41a18087003a111c63d808d117a23e428096310a9e02cc64181c3135e535a059c007266e1b6453b408d800e2c4c05b807d0686021c22380c5011a59f436c8d94811b01f40038447010e2c4c0628c83073a31ec05b8343003a30e436c81331b2a146436d80050166106c046834d07765a3c0d7408d810e007428c8005000e320c58980b70db229dc2ab807d073a0d0c9c888550ffa111c1a78003011a217c9b58e1102722ecc63a83930e66221c02981151b62380a046c087003a1464002807d069e000c1518007171e043458980b70db229dc2ab86eb073a0d0c9c8884f11b621543fe884d038226c44d6844701e6049c07b80f5022a042c04681190ee60f443d28ec1046a2eca08cd391109e236c42888390f660c3418581fb0f861f2c46c882f0d124cfc49f94b4822b00743e0410b8db6008c5d288870982155463a40b3803a13f422b8199023204541f980b3004503160038c7b016e0d0c00e80c5171e042c36c811f0a0258c4002837f069d047e003810d06864e4442888e710721fc43d981ff01f65a3c1bf8c8128ea1b44648410b800e043463d939110a2226442a87b30b0602dc0e083bf2cfa31b4ab180fb27c20ff4a2d8c590922065436c815b14ed0316003834318f64e4442888e70f66031436486dd0dce18d437b8c80818b001c1a18c7b2722214440d80c50a0258c4b3e944506fe26bc6e59329083218746e086611b7e07940fb8222818b001c1a18c7b2722215445c8851106a22643d980b72ac6031462c8c390db229dc1cd89bf18ea042c0098dc12d1e06740f28c6d059a09bc1408cd48217153c3939443000e02dc36c8a77003a5c949c8885111321fc44268dcb1902042c6368069023e0fcc244411f8046133c2a44069841e01a2085c58303820efc0878eb32d02056c3e940c5800e199c994945b18da0ff420a96811902) (ReplayFast.packedGroup 6 0xdaa042cf7b010a411c1289070810b02140899026810b058476f80c708760f9c2f58777000a07bc93b903900021404006804d013a0624832809b0bfa07e48339321146e552c12e81530e660bdc0428623067a0b742f0879f0c8a163c42d85930f8a204c207820d0222140c07d833a82c357e4838811f84ae409a089d07104ae3dea01cc687007239ea04ec60504c501fe22483f880f712ac1ba4075800e186c2f4818480a7014c16f4061800a113c00040538cfa19ec30980c5000e246c653861900a6040c003891b034e1cac030807f076a14ba030c1a700fe0cac12d863d11d205c2029c32b00fe001c33e867b0c32031448d8613034e1cac03d805300c2187c484870b00ea0c6c17d8dbb05f101d630f832b000e2424385861300fe19f433d8619018a246c0d3872b00f6014c03086df194e0224600899b0c76345c49880750602147c0b793a080eb4c2424181e9136e344a030ce971f8e096c0d484f880a701ec003891b0c26186433d867d018a069c395807f065609e40298e971f8e096ca2540538c3e0cac00389090a0201ec48d86130c3219ec33e80c5034e1cac03f8061066a027449882ef1cda014c0f48a05185201d461940618eee1b7c13c867d0ff201541be829700c1027630f800712121c2c48d86130c321cac33e8335126202742e982fd033205e42d5851e813b1ddc30986df000e187c48d82910636266c1c6863b27f612144be881c80f7186430f8a9d013a1ddc483936d24ce002c416807a813b19ec00380c50656027430f89090e16186433e808900020cc46d19593023d0276003861f013a19ec003891b194e19f40d3861902264c249b6853e818b001c30f80890cf61e2c116407f85be01fc003891b018a0c1c36e810082bf001c48d8cf6818b0ec4216407f818a09fa03ac10f037e01d403f415ba7960152060c819018238920acc9a705ed01fe253807e82a357e4002414b8e2e0002029d5dd2c5e15bc029414182823b3c2198eca828310fc21b9004827b3b5475e82551d8d04ee167898a826f5ab427d81a90ff104d6003891b0ec104ce0d3872b071d04c62e78788825b14a40a8411f85fa0eac17a411987d60e7c17f8caf09d2151208ac5430c1d04360af86c082171a4c16d86c2820f09a411e40f98a0219d201bc0071236255a010c021006d03de3ac8753034d03a6139814a819f0fbc1aa40a184062fea02bc39d049500ce2f382e30bad00be30289e102d100864a389450042015c01792f5026100864a380a1006616142c189450042257c08683f0804300bc2f380cf123a251c05089450bba1a442c4858501ee24a444d94ad0a6a008407492e7186a11944ca89bd0bae0b1430284fc819f251c05084c710d2218498a8944814325144b180a10856041c4a340b985ba189a050c0cf128e00bc4b18057014202e44af816101f224544a3895f02c203e401785ed10ce00fc4b08127089e1daa07cc02f0bda16242c285870b0603e41f9810b14de249453f8a7d08c6152c275410b8b12161c536805914e103e62c485850b06295c52e95bb14b502e607c89450172041e2668130817316242c1810718ae11f401785ed09de1dbc20980b90936308c48d86911329041e2c285870ac2326402c8c6881f300bc0838056814300bc02b80a101f2041e93d94a3007e042c3b540f9805e17b42c485850b0e160c3be847d0ad215bc1f989bb18c6321c6ad82a709a223aa050c0a1128e00bc0c082f112a6095c4a240a182ae041c3b5811512be00bca59896101f2229c3e280a1104a1c2c2dd4115805e528c3be847d0ad215cc2218cf30ade16242c285870b06318c6118c868217049c4b04107826a52dc4b040cf928e00bc0678963088a24b2067c82512c600bc9c780430b0a52dc4b080a110da21ac43488ab10f2064c4a2892908fa257c067894105e603e40ab867304722474a8d897081f316142c1855a819f16142c181650e8e1572050c5890b0e5f82017c94712322514083895f0e8203e44b1802f00ae095c4a985f1078216242c294090ece317430b8c78805f095c4a9874101f2258c501811512521d041288973014218fc0b0802f0bb6033c4b8825929d62502083c945026224644a2812d0ed6041c085832312c5042e08f891d025a1dac2ed85850b0e160c1f392a70216216c430853519461f1441588cd18d23264639897109ce016415b8933296a209408c8c12820f24644a2811f123a015c0838136825b176c096896300664ac4430889d04ae254c099813784b22502099c5870b0604cc28986ef12b6591c0f68961026b049c02b4133887a10bc4b08539104904b608f891d0b12161c2c180d71252346443d889d04ae254c266842b0a261bbc025895a820f0394083411f823e258c0968929111e257c23e93430263095c4a9412d8b123464262887a823f00cc67041198ee2598c2c4858713cd045604985890b0a563408a411785d20fb49a084e90a6e069a08ac5850b065a2a086c86102c235d2085c9471252258c2f080f681f316142c188a912d903de0c988752bf903d6bd694f910ae540c2f39423026e086a079c31f06320002077c61f2ab1014e2b480528167179c385862281470dbc36040978126025a046c25d0025021e224844f00aa1154000407d838a0d12029c9310a3d004e03e80131506014c0438aef011a0e6c1c28a31155a)))) (q (q (ReplayFast.packedGroup 6 0x122205ac91b04fe267416840a195da1bd455a407f800a01fc05a80a1032a1222050c00500fe19f433d870b01420f5c0b680f4816b074c05a407f800a1c2c56b81bf000a1c2ca6582450912179c9ad8f0b0c5210ac059860300fe3cc4b5d8f351e7603dc7628193040a09444058f330e1e3c5a050c005016a0912044c42b0112181c0508007123607a49d68657030902860af80070141057e3db808908564d8c2f4867b2f5a181c0038013043612242418e610e3e057c1b1817b00ce11ec00a92a904321474918417b84ee01540e2860c82bf022421593630bd2120c38f85eb0a5d051600a8146804b014c01240dd8c0a001c13c817b09f10226003891b0cf602244d381070459022604480750856037404487b701721d540a28489296e001421581450436149a0a2c42b011206ac215928881bb0224215867b028a06140af842b0bce03740d54185800e246c4d381bc82bf086c33d800712365eb40ff84890a4e058a0a2c089000e10ac0af81450436149c0c28163a96e00120a2c42b0112001c94481848113004c33d8089000e246c1bd87b7085617a405c87270f1616eca5b821b2d7a003c17f8527028a13dcb68809110410226003842b0112120c003867b12360dec10d84890ace0a1c233842b01ea5eb412f860511aa0cdc0b182431ca2091a12fc67b000e246c1bd842b04bd0a1e21597ad08f60054954898f04bf149c91841e987be4eb20e6c3ad17f9071637393ca81eb1d7407a418f8f4e5c6a067d0191b0a3e62066c1a706b6033c15240cb811a09fa064c3eb0a82563a057c32b000a4c246d1830105720a7405740c58bd2181ca798218815f4c2409e40338cfa00ca00dc2eb2afa006c86a84f88143246c062830680ef041c002407188de15f2009cbcd15a209e412e8013140a071405080af00e2298cbae87e1019901c602c80af00e202845688bfb04f209740098a0500ee09fc9db81cd187a26040658851031e1fc473f944e815f0d0c56840a195a20d0c13c805917f609740098a05094e30a4a2d827f038a2b4403b80a103ee499c9e586e7015e2b0a050c27900b22fec12e8013140a129c6148769018609fc05087bf0cba0714568807709f20afc9908a11258e097cbae83cd10aa02240648ec50e022532057c9850f5a1e9c61d8307187901c661b807103d222f202ccad1179a09e41a1825d0026281413f80730426016430f8c3a80b30704a88885110aa1fc43f1962118665a5402c81cd1852298c05786c684272b4412e8013140a01cc5e68343038230dc9c888550fc6084c30f93291876116c6194213940a30a46b392588123024434641b18426017c0d84143848a179c0a1800085033adc874427b8cf64a7411642458bce24ac122827284ef23c402a4081800e246c3808ca6807700ec04083f712f505fe01d9270829b05fc143814c84e71c2c1d380b284df18d405142658d0e0ac43a1849283f31b7c0b2808a83eb0acc0fa82c103f1098e00f92d684a74f3c44f93c6849323841aa80a283c30b4c07183c703c107961c081e5022908f613688f08473006c3d542358b9e1ba41be42278cba1d3209ac65b0269087e3c0821e83fb07540fe41078c3e0bb204cc099020d01fe302807e82a300240a84019802e006210dc1092e3d083e6d3864083c307841ca420d8a0219fa0d5c1ab0c51080e01f896883ff179c10d41fb88561c8203dc9e300f60ce20fcc2ab058640920fac33d06220aa415941e983d2001c5a041e997f612c45024069823601a20e9c16d251104f609e85d504ae094c7a5401f803e43520e7c45500c1072e16f85d3154502f631c863d04e1027e30a8c20806719ec019402f888a00ba011c0bd0046027c40c40b580023cbc79d8f35016a1c7c6bf8f331e6225fc76241c9a926027e04f817e8387112406a41bf8e16540a0ddc00f05fd06c6478860b094106be72d852e835300fc04041a388ca15aa0cec60509ce1124a608421002e4cac2e0869929f2287c17b41958e16113c9448499074e042429341718c0a05c200ec01d16d9064e0c08ee914c5062e68290f882f7060cb7741678036101414f41619262345c52a40d38a4e519c051c151257101462f4845c804b05ec0518063251e06a40cc81a10c0e077406993d304321974181811b063e0c6c0b081670bd6040c93b80251ac619f41688daf00a2253c1eb808502ba0ee40ab86b525fe0a6c235416180c64a3c0a8816081a74a3c33483690c0e05c4031928f035206640b385eb120e49dc984935b0896046c18f93d3001a034c385851b28b609bc388928f02f6028c0d481990c0e077417b805103ea1cac67481470aea12b43f2416780c6358c0b341899b7639c20bdc063251e36ec0b04171889258ba0b6d4b70b21028e303806304320c6c9e982a3251e09bc051816d02060aca051c60703ba0ca4051416d80c64f4c13382a325f2059e9478e7082cb05b40b9817e82c31e649e94029aec600a40bd415385ee02e208fc40b131a40d4124904c822751b465f4111877214ba07dc30f1731027658d958881370adc14d40979cd60d5a046c08d04f102168348f7b20e2047c042930920c5021683880fb1dbe10ec2ee88bb10b61f14042866b07ce044c81392770bd60544005800d1ef602741289065208e025c6b1809b04ca419c81c8e5b25820d9c0a384dd045a148207dc0850cd6) (ReplayFast.packedGroup 6 0xb2c2f1880d119a0484808809709ae4cac7e985c9296a1bac07b4097885600ac7c1901900ca32fc40482cb0bc62034466882b0a02137480b80971fa642443438979126649aca5a81b711fe101c39e8eb50ff5025e032842b00563e0c65f880911163ff440782cb0bc6203446681212022528c80b82551fe652dc76796bd00165304802804f001e00342f488ad25025d142948097201a11f480a874102260b242ac855f0b621a04092850a812f14a434e8459299a12147e185610a6e0d9415081df05ee149201ac0971f3209e49ee83ff1fca1ddc7d8816705460b941678f83006a3f4c0588aff043a017405b40b181b209747fe8065197e081c404880f0606204c41587e929ea25e4802835919d60ee40588ecf02ae049c9529013038640420b3c3b50776550c1ac815702f23f4c7c18979106220bc3f4880d07aa019465f4097a7ba09e413583ff1fca1ddc80a819320321d040b380972a86033c0c28a9907ce01920b3d0191f320a8c17282cf1f0600d47e9817b0d0e01940894097a0323e6404b87290e4643549908167090a3f4c06783570d0e2a2c375852b00c9064e13c826b05ce064c3a9809683270b9c13c826b1f3a0d741184185a02a122480b8741168505ee80c82a31fa61a1c741901682e71584242416380aa18a202bc0570239054e7f0848d1fc504fe5748adb09562752091c52104dd04765098576820b516c0d840f386c60e342bc40e380764062070cdbb02b9018e08e80e080bf068418d82fd12c900ae2a680f2802303cc2a680f300ca00446d18453000a00ac031805f02ca0b944bd402b81c6368cab2912508a63d8c015810505ca00cc6868a3d120e49448e3822f249904166d184530009038e071850102c503e62f4936281ef17a431340e380860b9428081dd2ad2041407182ad047a140411c94fa81c705e4aef401180ca004407940b7808a3b3a018c0e304fa0d940b9809906e20a62008c5e91b46004415182ef05ca0bcc16c94b70062457c0518f6324a2471c89283cb060a2024409820b07464902018d4b7016e0e9407b8f351e1e3c947ac8eff1d9e0c14018820b0506536a07bc0f724f203e409590e881f3178c0f5880d119a04ac2f194b5233903de377914b1e6a467407c91ed21d249e4a6d88090f8a587205bd4b7240204ac7b34011816e0044380889080cb03cc03280f7016e048c448870105ca00460218010824702dc947860705ca07e207bc06501e602dc02583fe816f52dc6d1800480cb03cc98480f3296e09e405b812301ee4724110806482475d9c07b82672a7502de13c80f3024640c41ff8eff027e3e6489485e91dfe0944863877704d602dc33e8127224a113c00f8152827f1c5c0939124824709e40ba812280370aec1678365003604fa091d16104ae2ebc8e440b78b7617a41bb862304fe5db430180b7024505d6133881c82bf0b3ca9841439dca40c410e903e82475c94540817482170034b5e40f78e1247fa079c0f3221248ec12b8ffc81e703cc07b800923ca0494afc8f5081ef559484240f39ffa48ec12c9210808b0cac07980452612000c0f68f5119923d94a1381ef1dca177412c82511ece3d0c78d8d771e4a008615b802081e701748e240d588860352077c0bd0485033631f93f4807703dc0a180330142179c003867d0cf6246c171815f013e03cc002844d007611d40d184830c7e054473888e1030e2be4a2293d918c2207201dc1850cfa19ec17180071236179c0af80a100660014226856b167a027c0a1815101de00ec085837902f500ee1998007096a00ec364852d01c239c201dc6a10a5a0334179803a819b028c0038eb9010a067c5068123019a2f42085c5ad1022065ca648c8d1aad03be050815102be00cc002844d0286179ca22817b01de028c931852d0b5a042c3bb8199064105ee050815102be00cc0bd418582be02840198007123619f433d82e3013e18fc0a8817b81de39c2079c0f302bf001c01980a11211050e01980a100ee03da086c37d090503e621b843f23d903de05080330cd103d6176800481e700cc0b640cd84125454a8840b392064b4a019c70d014e4b8401980a10849029e00183568067004c38685e70166181c9ad8355062e00cc32e92e110ae1c342f380a701f253244a782d0814f028468d87bf046500ce38680a706aa0b5400992e110ae028455b86351a3600ca059c0a705aa004c38680a10166541c68d898b0c6902d62e7846511d502ce97088570e1a00cc053801325c2215c38680a1034a346c302968d0c69029e009870d0142508c36086911a3603e41a940338bce0e9ca8380330c4502860ca80130142091424440a1814e1854046891b0142173c01940a1814e18540ca80a106d2004c38585e7268a11fc35e856d0eee01840a1865e814f0da42f3870b032a0f3c24c801301425eb4314808d12361804a7c82c5014e3a4c17386bf09021c7423f40a78c02180c2c08486814303d404680a1016609cc30180b481430da407a80cd00021c2c33d867d0466023448d861500660a1436487250026029c1e4831d01e61484a1081cb011a270c1b4870b0a021a8403f80a12692544c03989ee814f0da400080130e160d840058d3711c2029c3ae8488819b1c2c33d867d0466023448d861500660a1439285e7002604346d482e7282215b4066865e81eb004c385824101ea)) (q (ReplayFast.packedGroup 6 0x4862b28cee823f02346b341138aca26f2085c565069504260468a0481fb15941c840ef811a061a075c08d0529038e2b2849681c3159421440db8aca376206bc56506f503560468b3c81a3023468740cf811a283205ec5650f0d02e62b2814e816f159467440b18aca2b3a057c5651c1d025e0468db4812b159465340938aca1caa047c565133502262b2894e80f302340e8406f811a27da035c08d138901960468a1c80c3023450b405b811a27ba027c08d141101362b2822a808b036c8e5916f04a23f52021c18304f100b61b984bc805700ac0218ef700760384081402b80863bdc020803b008a00b401580431dee3b1c7a58f3f1e9a4a9c42d888b0bd607c40a8800b009a09e41288f191c323d2c79f8f4d254e216c44580431dee05442f581f10016013476382511e3206e46d0954b025a3d12026c6050892530421380951e89011602193091ded010e0f1813c800f001c48d899c806b04fc20e829500fa343a018c1c12a222144473818e804f4404018802721fa52dc77b85e9031a049c01640318856111401890ff21f252dc77b8f910d3600d423e81ae806b43d487b8a67040a19ac85493892f6500c687c802721fa52dc77b85950d3600c42a786a10e821d9c50e80fd18fd00c601d9102804f3e44a5180a12206368c016844f296e3bdc880802708fa1a6c87f81810b3e1d9c3a089c7000e596401a40278142440c88085db1b4600b42f4844f296e3bdc01390f700620f6c049863121f6010c31380f90b7617cc854979f03aa1f3a021c717006b04948704031a20243dc3188f910062346424580d508be43e2018c0351f2243dc049802710ee21e43e3803101b2434c26b84dd09ce43d422796bd0016010c85492c1086a43e2021d1011f22358c12890be806b013402790a9100643d2018d0f707b61f240ea81d90b6e42a4869880309ae43d426e818b0821007601a801d0062295408388e0806b00d400e80d1039e028a01ac0d100621854083801f08a6186c22695f900a609e4482867d0cf639c41e1883280630344083801f08aa014c137401d88a2001c00e877700b64d5c018801d0eee39c2018d3d90252047a014c24f0a1a1f5200fc0d10052007c01880132bf21822018c45301a100a630f82de803f021c22685ad03364b4a00dc007123602f44cd401184f200c400f803507ce01942278007002219f400d930d0ae204240144035803e00ec01a80430892516c02c87b7008a2072021c81d006a1edc00f803b00860164022c4b70905010e134861f0cba516c40c844d264200140e68356806b007c00d803508922074a2d836700b100d600d867d261a00a6008801f0c3e00d433e861b0c2a001c48d881d07fe0a0413383bb0772125c1aa401b805219f400f861f0cba001c008881d07fe4714133826900c20cac0f9801b0cbe010c0da862c8087050c093976c8053007c30f801100d6011401a8280803f2074021801f0052001c48d810704f6042c077401f808600a41f38065020e001c48d827b0cba08b44d383890c3200ec40e801f015e4762021c67d0086034440e83ff04ce00042f4801f0171010e003801101220112014c0071236041c13c827b005205d40004029800e0044022881d2642120c01440399c9e4c9a018c0090062187c2f593090a7e1ddc0088a69006b001c0298187015208ec29d4031801217ac984853f0c0e4db43bb810302a2001c48d862709be1bfc18381d71cda00941dc402b8906004a008c02b002200d480980391fca1bbc0948031203100e600885eb006a404c0f680eb1f06049c7674035806a36ec00840359f0600441b48ecf024a00247f24011802200ac7cc80351fca0d241a08afe806b00cc02e8ecf202e0cac0089019007210ac21e90132cb2022401a403980ba3b3c01586eb007222441ff40399f32004446793e9103a08743bb8fb0805700e40158369202500e60158ecf0072010c7cc8fe5044200442f290130142406416083cb101a23340378fd300f20e1c802843104c101e680c956f202101be05090190796203446680110bca023a021c0391f323b3c015901301421c5c021806f0546033c576821d06a23ec2037cb5505ca0ffa021c02b202600e405090190e2e405c1958ecf00223e0c4678aed00f24ddc39b8034807300247678fe5024a36ec7c14031a5ea3e0a015c0e3002200c47f2812902563e0c76780391f320b040378c47005500e60188fe502563b3c0948f83003a3ec47f280110a7205fc8028ff3085e0af49b380411fa500c6018805d1d9e01e40938f83007207b47cc40398022405c12a8039043a3fcc7e9815f1f6100c60188f990006010c5548ece808700c47cc812703da3e0a018c0110d42078c02e8ecf07d20a8c46780cf103a00c41ff402b82aa4fa2008cffd0056404c0088f83024e52dc76740119ffa00440219276802300441ff402b81423ff401583231f3100ae80c80651ffa078c2f1802b2022368c2278f83119e32fc404880d11162334090402b9ffa40640f180651b46113cb5e8f83119e002c65f94c11012203480287c5119a025c26b84dd016203e47d8802b258102c67fe8da31f0652dc7678717024a3f9204bc44f2d7a002ca6090051056368c7c185e31fa61a1c499901711fe0c0c80a80d7201a18c40fe89071f6100ae215802b1f0640647fe96bd001e019465f88091116) (q (ReplayFast.packedGroup 6 0xdf47034041807e004c020807d2842086c2bd407d8e2e1bfc30c801301160284176821b0f7e0c040ae84cd09061224000837d0ac222dc09681271b01010601f87170116028403e8103008101f600994210436049c1db404180260bb4a10821b05720a745918041029200aa01fc07d0016024401f407d80fe0bb403d801100fa05a4b5e8f5c807f004c176807b1da201fcbf485610f7e01f433d803b03f60a3c01f96bc80ff004ca10821b00fe2b1203dc08700f62b12043c501010e5b4404e80970b76204204bc501010e004cb6897e90ac25d1404b409d80265fa417684830112328c04bce8506aa03d2044d2a309922292043c07b00261404a10821b00ff01f4037cbbf038e0d0c6088bbf14b201bc603810f274a0efc230407b80f6004c0088433087e1404bf4856105da1efc03e81691e9e050433d803b2d7a0a3c2008f5a80fb004c3df929303325fa42b0851712d6263cb59800b002a5af4703407b80261efc280929303320bb4b6897ad1c2e03dc7a78b9f1c0d01ce0fb813a80e3057c09f815501d6025c03e86cf18e23ab4635406baf5a53e4019835706aa0574146831305a21cd42b0806b14221422016c0ef15f212ac016406181a6008c091404f809e1362020c02b00f63cea010cec51db200849848f2e80433cec762868f0042018479e8ec5262a218446680411e420994ab2802a80430f9c0388fbd010a3cbc65a807b00563b14039822900423c8416b8d7703dd01ee12c8ec480e73b141288f1680e3018479e406d8a4e03d2035c091005500be1f0802e80d302fc0344065803204ba030c03300fd00862ed8020807f00fc463404f8126083a026d2670209008e30a8023089e1154000804d009e085410c800b04ce49dc738404f8892186c30a804e809b008c28a84490c36185430f8019009a013e49886e700c9013603d80108047186c30f8019002205b4002801f089a19f433d94450262027c03d8005003a007c0a880110146008c53180cf185a013c73880a92516054a011cd8f1ce10066036861f06ae0d5400c80a70c36185403580230cb60134bf480a50f7e16b40cd87f900c21b841b680af0771018604f806100e1013603680230cfa09e402682128033186c30a865b00321edc04480db034e09e46a7876901860332036c06b00da5fa430d861f0cb601cc31a86f319360ba404f80b50ca901ce035806d0c3e196c0519559091200640d4800480db196c30f806b0c3600142268e5d0cfa007c06a806d191204c43c8406d8c6a0b7c051406b80b2021a011c67d0cb600dc30f801900d6196c6dd80370c36185430f801900da00140f080230b760abc72e40238cb6186c30a8037003201b400281e11b76187c22b8023001a09e41aa876900e61c3c0998d4f030501ce32d80e1015e4c8429740238cb600dc00c806d000a186c30a82790ed2008c0d080df2c4a03fc11340238cb6006413c80c30ed2186c30a8dbb0046065c07f852e804706b4011406b912201b4002404d8cb6002403082e90576173c30d861f003201ac13c89050ed216ec2268467008e04d402680f10172085c685406b8cb60024030861f06da0d5a030c61b0c3e027c0b384650b76120a02cc0a10c36185438b803700c2313402c852100d613a40ae974500cb024c1684059989a018405080370a2a135c0ae806500b101ae0328c4d059e112438b80110cbe015408f406580c219ec035806504f101ae050844f0f7e1454a1082e909a6027c3458d8f0159019633d871706aa31341678061089e186c30a85210cbe13a408d82d1012609b4079848880c31c5c1ab867b0e2e0d5401b800306d2113c0238449014202743df8073059e02cc30d861504f201643df821b28420d9c1dc8621062e02ba018caed15de2ad40188ae480b701ac032805b04a60182039c00302ba0db4189809f034e18f429740379b460da40458449006e07b462682e505a604f4157848315a201cc08440378cfa022c30a861b06d2368c0008037016e0364029844901ca039a01bc0ab006d039607281170231039e58d821504ce062206cc61f0a42508402c40b781160da46d180010c2a187c14992d904ce36ec073408b81163134169871706aa148c29386c50236181c36f80b702de4fea05bc08b189a0b4c38b86c503da0b941498d630a5d022e05b86190e221bfc1b48da30002181c05080d901fa120c1be808f0156056404a82bb0dbe36ec074808b07720be2055cc9d0cba02ac18d8c0129c64b6207ec0d91b4602dc30c87110dfe0da40008607014205942ec84b30cf6181c07e86df01d1059630c86ff06d2368c000860701560c940ac80fd01d300940b740d99b46122400940b786d2368c00086072f5a148c29380b70f7e40ac04594e32776508410c847902c102de05b860705b24aac483964d1bae059414940b78c0e189c2f597ad047e14ba046c48306fa072405b838b01d1011669780d9008900d6046803480af023402b411d811a047209fc08d027d02d62b280b4816715940594175811a079203dc08d00f505362b2814c813f159404f41678aca068a011c565004501262b280488263159409841598aca056208cc565023104ce2b28132822b023408a415f811a10720aac08d0819053e2b282008123023404841438aca087a096c565049904ae04689c28253023412541278aca137a092c08d09f1) (ReplayFast.packedGroup 6 0x32c000861f002200640028059000600b4030400380260004002844f00b2187c00c836700060b7c1ee400380260004002844f0906145400c821b06ce185430d80030772050c02c81cf0f7e12242d180070c9603b409c8037077600ec70a81e3051a0a8c1c181f708aa04ac30f82df00620084000801900260d9c24485610436153c24184590006004421580851752088c0f3881f00b6178402287fd018e05aa003c0130002120c30f8019120e0a2c11a8015071500160038009003e0012004c0010c2a186c0018013000e086c00483b902860eec2d681970f7e187c1aa8e030002185430d80168013000400385ad032e004cbf4856104361efc0a8861f00060064212852f06ce19ec13c94b702da00f40a7813d06aa002c18483270012009a003c0130002004400c861f005a00ec0038d5300c2003413c867d00ba0d5c1aa800300f2054430a861b0e3210942978d0b01c6083431a80991b4201a41f9814c800f000400880190c3e00b4003805d00c1001e33e8003000e0ee4000861f000a0d5c167835500f2054430a861b001e18d49ec801784f21ddc071400f8002185430d80130032003a003c0010c3e00141ab82cf06aa000c03c86150c36004c00c87b7000e18d4007d4450236335437384450119001e000861500761edc30d81210a9e187c0038011003200b416886c90069003600180010c3e0d5419580110032046c31a807080070004001816d000652dc00084450c3e113c019804b002650840ab801106aa0d5c18194450c6a10940ed82e5059e496c15a800d018e407c04d8fd6801b00040098003089e187ca10844506aa511431a804b06ae10941d593d9264212142a7832b01a1000e00680010026000c02c84570c3e120c244856906aa19f400080192a9619ec00086150c36006413c88170dce046c1fd810a801b0174001c00100260074002861f00462942000c00f0122003402e8003000200ac00b852703b5005e000802b28cd0036006800f800200ac036400d80020d5a005c6e704b63352004c21d08d9000633d800b00260004006807704e200241a6800f028a241a007c00b0002003403b8009000609c4009800f028e006ca498124801f002c00780010c26278403b8009069a000c30c82710126035c04087010f760b940124009801a0004083800b00260014004822d0106051c4da8482801b000400584cd00ee003400b852f0037184c30c827101261eec009801b2a961a9c1b64017801600043dd84cd00ee00341a686130c3209c404980d701021c0400789e105ca005c012c02b04f20ee4012817700c600a49ec4025802612140be954b04e9005e0008077001a0d34062400d801600040158011099a01dc06b80810252047408a839902ea0ed40134001820e186400581590e2e0bdc006802b002238e4000833100ae098c1cb400d8dfe025438b81590c3200345de82672612005c0298e70802f4c24088400d8c26186417b80930dfe025438b80a102b2005c083800b002600bc6c0803904ce051c241808b001a005493b8211120e0abc012805e805f1bfc3dd810d0025003e3dd801305d2023c007802f0dfe0432007c02f0f760ba404786190c26004c17b863d2d7a003c027402f80ee18643dd82e9002e184c380871704e2024cb4284d2802f1864309800b0f76263c0b480170db6069c04982ff00ce05a4083861313c200bc0a5400b8f76196c3098619007e09c4049804100de06e401f80410e2e1c04309865b001604dc358400b8026184c30c865b04e2024c06b8717016200ec23e87bb00561534b5e800b0752347c04895dd046e080a020c1b90cb61eec009848308ca023c174803f01624c8438b882701b900fe00981070c32184c32d804102b20bdc0938093007e120c000846500aa01346c081710ba500fe3dd86130c32196c02082f7012601bc01f40418f76004c01d86191ca601242328064807f1eec00996bd001e133430986190cb60bdc04981270dfe022c0ac803b020e00ac28f819102e200fc2e9816108ca360201fc2f50b7a07d4080829d004100ae00987bf0056196c01f86130182119404780bd05d24c844b5815b008500fe01f8051007e0bb43df8013005656ec32d82df01220a3c17f802106aa029c6f58d8304ce3bba01fc2ed0056010401f82df01225b4401080a703b5010601597ad008e0104291404780261efc015808b05da53e4bd695bb0cb6086c24482df0122148c01083bd06aa029c1ab806b0dce011c09d81a7026a37c407d40518f7e004c01595bb0cb60bfc00796bd2e8a0bb40ce81630d8a0002020c65b00a216ec03a8190807f32242dd8088805701cc01582ed007e01ec00887bf049201043c586030dce0b8407b8f5c8083004c3df929303325fa42b0803f00f6092401582ed29f25eb4008821b05a2010439a8f5d01f216ba039c03f0a4601fc03e88d300e501fe01f97ad0026180c373807501ee02ec483407d807e148c176807302360d54048802080eb1b9c089835500e901ce33d803f2f5a004c3df82d1008213fc064848302e601be0dd96bc8083004c2dd8145131d00ae01f807b0026508410d804118322efc0d9812b05da544437a88510d46206c0488ac5038e08940108073005501060099421043601bc562403f80820054005803f00261efc37f96bd0906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36667 : (runProg 6 (evenMask 217) (s36667,get4 s36667 0) p36667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h38 h42 h70 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36667 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R (R Z6999 u70 70) u118 118),(R u1 Z4 1)⟩,⟨Z935,Z4867,(R Z7672 u104 104),Z935⟩,⟨Z1774,(R Z5758 u38 38),Z1774,Z1774⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6452,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3680,(R Z7126 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5213 u38 38) u84 84),Z1235,Z1235⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5850 u42 42) u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2914 49),Z6628,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3881,(R Z7246 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1340,(R (R Z5447 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2242,(R Z6056 u70 70),Z2242,Z2242⟩,⟨(R u116 Z3106 116),Z6759,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z722 u70 70),Z4574,(R Z7437 u104 104),(R Z722 u70 70)⟩,⟨Z1499,(R Z5623 u38 38),Z1499,Z1499⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6892 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R (R Z7036 u70 70) u118 118),(R u65 Z31 65)⟩,⟨Z984,Z4892,Z7707,Z984⟩,⟨Z1812,Z5777,Z1812,Z1812⟩,⟨(R u116 Z2694 116),Z6496,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R Z7172 u118 118),(R u65 Z239 65)⟩,⟨Z1287,(R Z5239 u84 84),Z1287,Z1287⟩,⟨(R Z2028 u104 104),Z5935,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6671,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z576 12),Z4158,(R Z7270 u118 118),(R u12 Z576 12)⟩,⟨Z1388,(R (R Z5533 u38 38) u96 96),Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6083 u70 70),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),Z6806,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4650 u42 42) u106 106),(R Z7576 u118 118),(R u79 Z747 79)⟩,⟨(R u22 Z1517 22),(R Z5663 u38 38),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2492,Z6236,Z2492,Z2492⟩,⟨(R u63 Z3265 63),(R Z6916 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7063,(R u65 Z69 65)⟩,⟨(R Z1072 u86 86),(R Z5127 u96 96),(R Z7777 u104 104),(R Z1072 u86 86)⟩,⟨(R Z1843 u52 52),(R Z5804 u38 38),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2750 u118 118),Z6548,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3767,Z7192,(R u79 Z344 79)⟩,⟨Z1303,(R (R Z5268 u38 38) u84 84),Z1303,Z1303⟩,⟨Z2083,Z5991,Z2083,Z2083⟩,⟨(R Z3014 u106 106),(R Z6716 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4342 u42 42) u106 106),Z7321,(R u15 Z634 15)⟩,⟨(R u12 Z1410 12),(R Z5556 u38 38),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2338,Z6126,Z2338,Z2338⟩,⟨Z3194,Z6830,Z3194,Z3194⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4718,(R Z7598 u104 104),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5711 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6291,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R Z6937 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7107,(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R Z5157 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1896 u38 38),Z5826,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),Z6582,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,Z7227,(R u65 Z437 65)⟩,⟨Z1324,(R Z5290 u84 84),Z1324,Z1324⟩,⟨Z2203,Z6027,Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6737,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4482,(R (R Z7381 u104 104) u118 118),Z689⟩,⟨Z1471,(R (R Z5591 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2376,Z6168,Z2376,Z2376⟩,⟨(R Z3225 u118 118),(R Z6861 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4822,Z7642,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6408,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z6973 u70 70),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7007 u70 70) u118 118),(R u1 Z18 1)⟩,⟨Z940,(R Z4872 u38 38),Z7681,Z940⟩,⟨Z1786,Z5762,Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6464,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3696,(R Z7135 u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨Z1259,(R Z5225 u84 84),Z1259,Z1259⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5857,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6636 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3885,(R Z7250 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1356,Z5469,Z1356,Z1356⟩,⟨(R u12 Z2252 12),(R Z6063 u70 70),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3110,Z6764,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z730 15),(R Z4606 u38 38),Z7448,(R u15 Z730 15)⟩,⟨Z1504,(R (R Z5632 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6208 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6900 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7042,(R u1 Z37 1)⟩,⟨Z1023,Z4901,(R Z7717 u104 104),Z1023⟩,⟨Z1817,(R (R (R Z5789 u38 38) u42 42) u106 106),Z1817,Z1817⟩,⟨(R u116 (R Z2698 u84 84) 116),Z6512,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩⟩,⟨⟨(R u22 Z261 22),Z3745,Z7177,(R u22 Z261 22)⟩,⟨Z1291,(R Z5245 u84 84),Z1291,Z1291⟩,⟨Z2038,Z5960,Z2038,Z2038⟩,⟨(R Z2989 u42 42),(R Z6683 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u12 Z581 12),Z4186,(R (R Z7276 u104 104) u118 118),(R u12 Z581 12)⟩,⟨Z1393,(R Z5539 u96 96),Z1393,Z1393⟩,⟨Z2295,(R (R Z6094 u70 70) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z6816 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4659 u42 42) u106 106),Z7580,(R u79 Z751 79)⟩,⟨Z1523,(R Z5679 u38 38),Z1523,Z1523⟩,⟨(R Z2502 u104 104),Z6250,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3269 63),(R Z6921 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3604,Z7071,Z88⟩,⟨(R u22 Z1082 22),(R Z5138 u96 96),(R Z7810 u118 118),(R u22 Z1082 22)⟩,⟨(R u116 Z1852 116),(R Z5811 u38 38),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u22 Z2768 22),(R Z6562 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z374 u24 24),Z3789,Z7196,(R Z374 u24 24)⟩,⟨Z1307,(R Z5273 u84 84),Z1307,Z1307⟩,⟨(R Z2107 u42 42),(R Z6001 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R Z6721 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4394 u42 42) u106 106),Z7333,(R u79 Z648 79)⟩,⟨(R u12 Z1414 12),Z5563,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨Z3199,Z6835,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z768 15),(R Z4770 u84 84),(R Z7617 u104 104),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5716 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6323 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R Z6945 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R Z7111 u104 104),Z139⟩,⟨(R u88 Z1158 88),(R Z5162 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1905,(R (R Z5838 u42 42) u106 106),Z1905,Z1905⟩,⟨Z2855,Z6588,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R Z7231 u104 104),(R u65 Z447 65)⟩,⟨Z1328,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1328,Z1328⟩,⟨Z2218,(R Z6032 u70 70),Z2218,Z2218⟩,⟨Z3068,Z6744,Z3068,Z3068⟩⟩,⟨⟨Z694,Z4510,(R Z7397 u118 118),Z694⟩,⟨Z1480,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1480,Z1480⟩,⟨Z2383,Z6175,Z2383,Z2383⟩,⟨(R Z3229 u118 118),Z6869,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4849 u96 96),Z7647,(R u22 Z877 22)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5736 u42 42) u96 96) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6423 u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3418,(R Z6977 u70 70),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7016 u70 70) u104 104),(R u65 Z22 65)⟩,⟨Z961,Z4878,(R Z7690 u104 104),Z961⟩,⟨Z1791,(R (R Z5768 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z6476,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,Z7144,(R u1 Z200 1)⟩,⟨Z1265,(R Z5229 u84 84),Z1265,Z1265⟩,⟨Z1984,Z5864,Z1984,Z1984⟩,⟨(R u113 Z2946 113),(R Z6651 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4018,Z7257,(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5490 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u12 Z2262 12),(R Z6068 u70 70),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u116 Z3114 116),Z6774,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4622 u42 42) u106 106),(R Z7470 u104 104),(R u15 Z737 15)⟩,⟨(R u22 Z1509 22),Z5643,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6215,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6906 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,(R Z7046 u104 104),(R u1 Z41 1)⟩,⟨(R u22 Z1032 22),(R (R (R Z5066 u42 42) u84 84) u106 106),(R Z7734 u104 104),(R u22 Z1032 22)⟩,⟨Z1822,(R Z5794 u38 38),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R Z6525 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3758,(R Z7181 u104 104),(R u15 Z320 15)⟩,⟨Z1295,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1295,Z1295⟩,⟨Z2048,Z5966,Z2048,Z2048⟩,⟨Z2995,Z6688,Z2995,Z2995⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z4212 u84 84) u96 96),(R Z7285 u118 118),(R u12 Z588 12)⟩,⟨(R u12 Z1400 12),(R (R Z5544 u42 42) u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2318,(R Z6100 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6820,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4663 u42 42) u106 106),Z7584,(R u79 Z755 79)⟩,⟨Z1545,(R (R Z5689 u42 42) u106 106),Z1545,Z1545⟩,⟨(R u49 Z2511 49),Z6264,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R (R Z6925 u70 70) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7095,(R u1 Z100 1)⟩,⟨(R u22 Z1086 22),(R Z5146 u96 96),(R Z7826 u104 104),(R u22 Z1086 22)⟩,⟨Z1859,(R Z5816 u38 38),Z1859,Z1859⟩,⟨(R u63 Z2820 63),Z6568,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3829,Z7215,(R u88 Z396 88)⟩,⟨Z1316,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1316,Z1316⟩,⟨Z2125,Z6007,Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z6726 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4430,(R Z7341 u118 118),(R u79 Z659 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5568 u42 42) u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2351,Z6150,Z2351,Z2351⟩,⟨Z3209,(R Z6841 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4775 u38 38) u84 84),(R Z7628 u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨Z1629,(R (R Z5721 u38 38) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R Z6342 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z6962 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3651,(R Z7116 u118 118),(R u12 Z155 12)⟩,⟨Z1171,(R (R Z5172 u42 42) u106 106),Z1171,Z1171⟩,⟨Z1912,(R (R Z5842 u42 42) u106 106),Z1912,Z1912⟩,⟨(R (R Z2881 u24 24) u52 52),Z6600,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z455,Z3866,(R Z7236 u118 118),Z455⟩,⟨Z1332,(R Z5299 u84 84),Z1332,Z1332⟩,⟨Z2229,(R Z6038 u70 70),Z2229,Z2229⟩,⟨(R Z3093 u52 52),Z6749,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z707,(R Z4530 u96 96),Z7423,Z707⟩,⟨Z1490,(R Z5608 u38 38),Z1490,Z1490⟩,⟨Z2390,Z6186,Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R Z6883 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4855 u96 96),(R Z7658 u118 118),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5748 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2577 113),Z6431,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3434,(R Z6982 u70 70),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7021 u70 70) u104 104),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z4885 u42 42) u106 106),Z7696,(R Z967 u84 84)⟩,⟨Z1799,(R (R Z5772 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u116 Z2684 116),Z6491,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7161 u118 118),(R u65 Z232 65)⟩,⟨Z1282,(R Z5234 u84 84),Z1282,Z1282⟩,⟨Z2019,Z5883,Z2019,Z2019⟩,⟨(R u113 Z2955 113),Z6656,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4034,(R Z7263 u118 118),(R u79 Z556 79)⟩,⟨Z1377,(R Z5510 u96 96),Z1377,Z1377⟩,⟨Z2276,(R Z6078 u70 70),Z2276,Z2276⟩,⟨Z3120,Z6782,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z743 79),Z4634,Z7567,(R u79 Z743 79)⟩,⟨Z1513,(R (R Z5654 u38 38) u96 96),Z1513,Z1513⟩,⟨Z2472,(R Z6227 u118 118),Z2472,Z2472⟩,⟨(R u127 Z3260 127),(R (R Z6910 u70 70) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7056,(R u1 Z45 1)⟩,⟨Z1065,(R (R Z5095 u42 42) u106 106),(R Z7749 u104 104),Z1065⟩,⟨Z1829,(R (R (R Z5799 u38 38) u42 42) u106 106),Z1829,Z1829⟩,⟨(R u113 Z2739 113),Z6536,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3762,Z7187,(R u79 Z335 79)⟩,⟨Z1299,(R (R Z5264 u84 84) u96 96),Z1299,Z1299⟩,⟨(R Z2052 u38 38),Z5984,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3006,(R Z6712 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z618,(R (R (R Z4226 u42 42) u84 84) u106 106),Z7295,Z618⟩,⟨(R u12 Z1404 12),(R Z5551 u38 38),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2328,Z6108,Z2328,Z2328⟩,⟨Z3182,Z6825,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z760 15),Z4686,(R Z7590 u104 104),(R u15 Z760 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5704,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),Z6280,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z6931 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7100 u104 104),(R u65 Z116 65)⟩,⟨(R u22 Z1096 22),(R (R Z5150 u42 42) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1871,(R (R Z5820 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6575 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,Z7219,(R u1 Z414 1)⟩,⟨Z1320,(R (R Z5283 u38 38) u84 84),Z1320,Z1320⟩,⟨(R Z2134 u106 106),Z6012,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z6731,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z676,Z4454,Z7365,Z676⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6161 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3216,(R Z6849 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4781 u84 84),(R Z7636 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6348,Z2541,Z2541⟩,⟨Z3352,(R (R Z6969 u70 70) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3665,Z7120,(R u12 Z161 12)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5176 u42 42) u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1922,(R (R Z5846 u42 42) u106 106),Z1922,Z1922⟩,⟨(R (R Z2885 u24 24) u52 52),Z6612,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u12 Z471 12),Z3875,(R Z7241 u104 104),(R u12 Z471 12)⟩,⟨Z1336,(R Z5308 u84 84),Z1336,Z1336⟩,⟨Z2237,(R Z6049 u70 70),Z2237,Z2237⟩,⟨(R Z3097 u52 52),Z6754,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z716,(R Z4546 u96 96),Z7429,Z716⟩,⟨Z1494,Z5613,Z1494,Z1494⟩,⟨(R Z2397 u106 106),Z6194,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6888 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z922,Z4862,(R Z7667 u104 104),Z922⟩,⟨(R Z1762 u106 106),(R Z5753 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2608 49),(R Z6442 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,(R Z6991 u70 70),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R Z7000 u70 70),(R u1 Z5 1)⟩,⟨Z937,(R Z4868 u38 38),(R Z7676 u118 118),Z937⟩,⟨Z1775,(R Z5759 u38 38),Z1775,Z1775⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6455,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3689,Z7127,(R Z189 u76 76)⟩,⟨Z1247,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1247,Z1247⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5851 u42 42) u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2917 49),(R Z6631 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3882,Z7247,(R (R Z508 u76 76) u106 106)⟩,⟨Z1341,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1341,Z1341⟩,⟨Z2248,(R Z6058 u70 70),Z2248,Z2248⟩,⟨Z3107,Z6760,Z3107,Z3107⟩⟩,⟨⟨(R Z723 u70 70),(R Z4590 u38 38),Z7439,(R Z723 u70 70)⟩,⟨Z1500,Z5628,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6203,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7038,(R u65 Z34 65)⟩,⟨(R (R Z992 u24 24) u52 52),Z4894,Z7711,(R (R Z992 u24 24) u52 52)⟩,⟨Z1813,Z5779,Z1813,Z1813⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6500,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R Z244 u70 70),Z3739,Z7173,(R Z244 u70 70)⟩,⟨Z1288,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1288,Z1288⟩,⟨Z2035,(R Z5954 u70 70),Z2035,Z2035⟩,⟨Z2978,Z6672,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z578 12),(R (R Z4162 u42 42) u106 106),Z7271,(R u12 Z578 12)⟩,⟨Z1389,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6084 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),Z6807,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4651 u42 42) u106 106),Z7577,(R u79 Z748 79)⟩,⟨(R u22 Z1518 22),(R (R Z5665 u42 42) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2493,Z6242,Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R Z6917 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R Z7066 u118 118),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),Z5128,(R (R Z7780 u104 104) u118 118),(R Z1074 u86 86)⟩,⟨Z1846,(R Z5805 u38 38),Z1846,Z1846⟩,⟨(R u22 Z2757 22),Z6551,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z7193,(R u79 Z346 79)⟩,⟨Z1304,(R Z5269 u84 84),Z1304,Z1304⟩,⟨Z2096,Z5994,Z2096,Z2096⟩,⟨(R Z3015 u106 106),(R Z6718 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4370,Z7327,(R u79 Z645 79)⟩,⟨(R u12 Z1411 12),(R Z5558 u38 38),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2339,Z6128,Z2339,Z2339⟩,⟨Z3195,(R Z6832 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4757 u96 96),(R Z7603 u118 118),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5713 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6292,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R (R Z6939 u70 70) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7108,(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5158 u38 38) u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1899,Z5828,Z1899,Z1899⟩,⟨(R u127 Z2849 127),Z6583,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,Z7228,(R u65 Z440 65)⟩,⟨Z1325,(R Z5291 u84 84),Z1325,Z1325⟩,⟨Z2212,Z6028,Z2212,Z2212⟩,⟨(R u127 Z3061 127),Z6739,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4498,(R Z7386 u118 118),Z690⟩,⟨Z1473,(R Z5598 u96 96),Z1473,Z1473⟩,⟨Z2377,Z6170,Z2377,Z2377⟩,⟨Z3226,(R Z6864 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z864,(R Z4827 u96 96),Z7643,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6412,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z6974 u70 70),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7008 u70 70),(R u65 Z19 65)⟩,⟨Z941,(R Z4873 u38 38),(R Z7687 u118 118),Z941⟩,⟨Z1787,Z5763,Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6467 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3697,Z7136,(R (R Z193 u76 76) u84 84)⟩,⟨Z1260,(R (R Z5226 u38 38) u84 84),Z1260,Z1260⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6639 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z3998,Z7252,Z512⟩,⟨Z1364,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1364,Z1364⟩,⟨Z2259,(R Z6064 u70 70),Z2259,Z2259⟩,⟨(R u116 Z3111 116),Z6767,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4610 u38 38),(R Z7451 u118 118),(R u15 Z731 15)⟩,⟨(R u22 Z1505 22),(R (R Z5633 u42 42) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6211,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6901 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7043,(R u1 Z38 1)⟩,⟨(R u22 Z1025 22),(R Z5059 u84 84),(R Z7725 u118 118),(R u22 Z1025 22)⟩,⟨Z1818,(R Z5790 u38 38),Z1818,Z1818⟩,⟨(R u116 (R Z2699 u84 84) 116),Z6514,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3746,Z7178,(R Z269 u38 38)⟩,⟨Z1292,(R Z5246 u84 84),Z1292,Z1292⟩,⟨Z2039,Z5962,Z2039,Z2039⟩,⟨(R Z2990 u42 42),(R Z6684 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4198 u84 84),(R Z7277 u104 104),(R u12 Z585 12)⟩,⟨Z1394,(R Z5541 u96 96),Z1394,Z1394⟩,⟨Z2300,(R (R Z6096 u70 70) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6817,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4660 u42 42) u106 106),(R Z7581 u104 104),(R u79 Z752 79)⟩,⟨Z1532,(R (R Z5680 u42 42) u106 106),Z1532,Z1532⟩,⟨(R Z2504 u104 104),Z6252,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R Z6922 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z7077,(R u1 Z89 1)⟩,⟨(R u22 Z1083 22),(R (R Z5139 u38 38) u96 96),(R Z7817 u118 118),(R u22 Z1083 22)⟩,⟨Z1853,(R Z5812 u38 38),Z1853,Z1853⟩,⟨(R Z2774 u38 38),(R Z6563 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z378 u24 24),Z3813,Z7197,(R Z378 u24 24)⟩,⟨Z1308,(R Z5274 u84 84),Z1308,Z1308⟩,⟨(R Z2108 u42 42),(R Z6002 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6722 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4406,(R Z7336 u104 104),(R u79 Z656 79)⟩,⟨Z1416,Z5565,Z1416,Z1416⟩,⟨Z2345,(R Z6143 u104 104),Z2345,Z2345⟩,⟨Z3200,(R Z6837 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),(R Z4771 u84 84),(R Z7621 u118 118),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5717 u38 38) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6328,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R Z6959 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z7112,Z141⟩,⟨(R u88 Z1159 88),(R Z5164 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1906,(R (R Z5839 u42 42) u106 106),Z1906,Z1906⟩,⟨Z2859,(R Z6595 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),Z3862,Z7232,(R u65 Z449 65)⟩,⟨Z1329,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1329,Z1329⟩,⟨Z2219,(R Z6034 u70 70),Z2219,Z2219⟩,⟨Z3071,(R Z6746 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z695,(R (R Z4518 u38 38) u96 96),Z7411,Z695⟩,⟨Z1481,(R Z5604 u96 96),Z1481,Z1481⟩,⟨Z2384,Z6176,Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z6870,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z888,(R (R Z4850 u38 38) u96 96),(R Z7650 u118 118),Z888⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5737 u42 42) u96 96) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6424 u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3420,(R Z6978 u70 70),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7017 u70 70) u104 104),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4882,Z7692,(R Z964 u84 84)⟩,⟨Z1796,(R (R Z5769 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u116 Z2678 116),Z6480,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7150 u118 118),(R u1 Z201 1)⟩,⟨Z1268,(R Z5230 u84 84),Z1268,Z1268⟩,⟨Z2002,Z5865,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z6652 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4022 u42 42) u106 106),(R Z7258 u104 104),(R u79 Z550 79)⟩,⟨Z1371,(R (R Z5491 u42 42) u106 106),Z1371,Z1371⟩,⟨(R Z2263 u42 42),(R Z6070 u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u116 Z3115 116),Z6775,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4623 u42 42) u106 106),(R (R Z7472 u104 104) u118 118),(R u15 Z739 15)⟩,⟨Z1510,Z5647,Z1510,Z1510⟩,⟨Z2454,Z6216,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6907 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,Z7048,(R u1 Z42 1)⟩,⟨Z1037,(R Z5071 u84 84),Z7736,Z1037⟩,⟨Z1823,(R (R (R Z5796 u38 38) u42 42) u106 106),Z1823,Z1823⟩,⟨(R u49 Z2707 49),(R Z6527 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3759,Z7183,(R u79 Z328 79)⟩,⟨Z1296,(R (R Z5260 u84 84) u96 96),Z1296,Z1296⟩,⟨Z2049,Z5968,Z2049,Z2049⟩,⟨Z2998,(R Z6696 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u12 Z589 12),(R Z4213 u84 84),Z7286,(R u12 Z589 12)⟩,⟨Z1401,Z5547,Z1401,Z1401⟩,⟨Z2319,Z6103,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6821,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4666 u42 42) u106 106),(R Z7586 u118 118),(R u79 Z757 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5690 u42 42) u106 106),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6268 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z6926 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7096,(R u1 Z101 1)⟩,⟨(R u22 Z1093 22),(R Z5147 u96 96),(R (R Z7832 u104 104) u118 118),(R u22 Z1093 22)⟩,⟨(R u116 Z1860 116),(R (R Z5817 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u63 Z2823 63),Z6571,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3830,Z7216,(R (R Z401 u70 70) u104 104)⟩,⟨Z1317,(R (R Z5279 u38 38) u84 84),Z1317,Z1317⟩,⟨(R Z2130 u106 106),Z6008,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6727 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R Z7351 u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5569 u42 42) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2352,Z6151,Z2352,Z2352⟩,⟨Z3210,Z6843,Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4776 u84 84),(R Z7632 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1630 u24 24),(R (R Z5722 u38 38) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6343 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R (R Z6964 u70 70) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3654,Z7117,(R u12 Z158 12)⟩,⟨Z1174,(R (R Z5173 u42 42) u106 106),Z1174,Z1174⟩,⟨Z1918,(R (R Z5843 u42 42) u106 106),Z1918,Z1918⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6603 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z459,Z3868,Z7237,Z459⟩,⟨Z1333,(R Z5302 u84 84),Z1333,Z1333⟩,⟨Z2230,(R Z6040 u70 70),Z2230,Z2230⟩,⟨Z3094,Z6751,Z3094,Z3094⟩⟩,⟨⟨Z709,(R Z4534 u96 96),Z7424,Z709⟩,⟨Z1491,Z5609,Z1491,Z1491⟩,⟨Z2394,Z6188,Z2394,Z2394⟩,⟨(R u63 Z3237 63),(R Z6884 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z914 u84 84),(R Z4857 u96 96),(R Z7660 u104 104),(R Z914 u84 84)⟩,⟨Z1751,(R Z5749 u96 96),Z1751,Z1751⟩,⟨Z2594,Z6432,Z2594,Z2594⟩,⟨Z3436,(R (R Z6985 u70 70) u104 104),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R Z7027 u70 70),(R u65 Z28 65)⟩,⟨Z972,(R (R Z4887 u42 42) u106 106),(R Z7698 u104 104),Z972⟩,⟨Z1800,(R (R Z5773 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u116 Z2685 116),Z6492,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7165 u118 118),(R u65 Z233 65)⟩,⟨Z1283,(R (R Z5236 u84 84) u96 96),Z1283,Z1283⟩,⟨(R Z2024 u104 104),Z5915,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4042,Z7264,(R u79 Z557 79)⟩,⟨Z1381,(R (R Z5514 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2285,(R Z6079 u70 70),Z2285,Z2285⟩,⟨Z3124,(R Z6786 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),Z4642,Z7568,(R u79 Z744 79)⟩,⟨(R u22 Z1514 22),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2477,(R Z6228 u118 118),Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R Z6911 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,Z7057,(R u65 Z63 65)⟩,⟨Z1069,(R (R Z5108 u42 42) u106 106),(R (R Z7752 u104 104) u118 118),Z1069⟩,⟨Z1831,(R (R (R Z5800 u38 38) u42 42) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,Z7189,(R u79 Z340 79)⟩,⟨Z1300,(R (R Z5265 u84 84) u96 96),Z1300,Z1300⟩,⟨(R Z2053 u38 38),Z5985,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3009,(R Z6713 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z621 15),(R Z4230 u84 84),Z7296,(R u15 Z621 15)⟩,⟨Z1405,(R (R (R Z5552 u38 38) u42 42) u106 106),Z1405,Z1405⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨Z3184,(R Z6827 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z761 15),Z4694,Z7592,(R u15 Z761 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5708 u38 38) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6286 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6934 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z7102,(R u65 Z117 65)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5152,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z1892 u38 38),(R (R Z5821 u42 42) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6576 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R Z7220 u104 104),(R u1 Z415 1)⟩,⟨Z1321,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1321,Z1321⟩,⟨Z2135,Z6016,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6732,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z678,Z4462,(R Z7368 u118 118),Z678⟩,⟨Z1464,Z5576,Z1464,Z1464⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6163 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3219,Z6850,Z3219,Z3219⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4782 u84 84),Z7637,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5728 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6404,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z6970 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3666,(R Z7121 u104 104),Z164⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5177 u42 42) u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1923,(R (R Z5847 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6623 u118 118),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z484 u42 42),Z3878,Z7242,(R Z484 u42 42)⟩,⟨Z1337,(R Z5309 u84 84),Z1337,Z1337⟩,⟨Z2238,(R Z6050 u70 70),Z2238,Z2238⟩,⟨(R u116 Z3099 116),Z6755,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4548 u96 96),(R Z7432 u118 118),(R Z718 u70 70)⟩,⟨Z1495,Z5614,Z1495,Z1495⟩,⟨Z2398,Z6195,Z2398,Z2398⟩,⟨(R u63 Z3242 63),(R Z6889 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z925,Z4863,(R Z7668 u104 104),Z925⟩,⟨(R Z1763 u106 106),(R (R (R Z5754 u38 38) u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2609 49),(R Z6443 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3454,(R Z6992 u70 70),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R (R Z7002 u70 70) u104 104),(R u1 Z6 1)⟩,⟨Z938,(R (R (R Z4869 u38 38) u42 42) u106 106),Z7677,Z938⟩,⟨Z1782,(R Z5760 u38 38),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6456,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3690,(R Z7130 u104 104),(R Z190 u84 84)⟩,⟨Z1248,(R Z5222 u84 84),Z1248,Z1248⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5852 u42 42) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6632 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3883,Z7248,(R (R Z509 u76 76) u106 106)⟩,⟨Z1343,(R Z5464 u38 38),Z1343,Z1343⟩,⟨(R u12 Z2249 12),(R Z6060 u70 70),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u116 Z3108 116),(R Z6762 u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4594 u38 38) u42 42) u106 106),(R Z7442 u118 118),(R u15 Z726 15)⟩,⟨(R u22 Z1502 22),Z5629,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6204,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6896 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z7040,Z35⟩,⟨(R (R Z995 u24 24) u52 52),Z4899,(R Z7713 u104 104),(R (R Z995 u24 24) u52 52)⟩,⟨Z1814,Z5784,Z1814,Z1814⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6507 u104 104),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u22 Z250 22),Z3741,Z7175,(R u22 Z250 22)⟩,⟨Z1289,(R Z5243 u84 84),Z1289,Z1289⟩,⟨Z2036,(R Z5955 u70 70),Z2036,Z2036⟩,⟨Z2987,Z6674,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z579 12),Z4174,(R Z7273 u104 104),(R u12 Z579 12)⟩,⟨Z1390,(R Z5536 u96 96),Z1390,Z1390⟩,⟨(R Z2293 u76 76),(R Z6086 u70 70),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3152 127),(R Z6811 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4654 u42 42) u106 106),Z7578,(R u79 Z749 79)⟩,⟨Z1519,Z5671,Z1519,Z1519⟩,⟨Z2496,Z6246,Z2496,Z2496⟩,⟨(R u63 Z3267 63),(R Z6919 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7067,(R u65 Z71 65)⟩,⟨Z1075,(R Z5129 u38 38),(R Z7789 u118 118),Z1075⟩,⟨(R u116 Z1847 116),(R Z5806 u38 38),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u22 Z2762 22),Z6552,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z353,Z3773,Z7194,Z353⟩,⟨Z1305,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1305,Z1305⟩,⟨(R Z2104 u42 42),Z5995,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3016 u106 106),(R Z6719 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4378 u96 96),(R Z7330 u118 118),(R u79 Z646 79)⟩,⟨Z1412,(R (R Z5559 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2340,Z6132,Z2340,Z2340⟩,⟨Z3196,Z6833,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4761 u42 42) u106 106),Z7604,(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5714 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6300,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z6941 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7109,(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z5159 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1900,Z5833,Z1900,Z1900⟩,⟨(R u127 Z2850 127),Z6584,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3859,Z7229,(R u65 Z441 65)⟩,⟨Z1326,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1326,Z1326⟩,⟨Z2214,(R Z6030 u70 70),Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6741 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4502,(R Z7390 u118 118),Z691⟩,⟨Z1478,(R (R Z5599 u38 38) u96 96),Z1478,Z1478⟩,⟨Z2378,Z6172,Z2378,Z2378⟩,⟨(R Z3227 u118 118),(R (R Z6867 u104 104) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u22 Z875 22),Z4828,(R Z7645 u104 104),(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6416,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R Z6975 u70 70) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7009 u70 70) u104 104),(R u65 Z20 65)⟩,⟨Z943,(R Z4874 u38 38),Z7688,Z943⟩,⟨Z1788,Z5764,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z6472,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3699,(R Z7138 u104 104),Z194⟩,⟨Z1262,(R Z5227 u84 84),Z1262,Z1262⟩,⟨Z1978,Z5860,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R (R Z6646 u104 104) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4006 u96 96),(R Z7255 u118 118),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1366,(R (R Z5481 u42 42) u106 106),Z1366,Z1366⟩,⟨(R u12 Z2260 12),(R Z6066 u70 70),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u116 Z3112 116),Z6768,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4614 u38 38),(R Z7459 u118 118),(R u15 Z734 15)⟩,⟨Z1506,(R (R Z5634 u42 42) u106 106),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6902 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,Z7044,(R u1 Z39 1)⟩,⟨(R u22 Z1027 22),(R (R Z5062 u84 84) u96 96),Z7726,(R u22 Z1027 22)⟩,⟨Z1819,(R Z5792 u38 38),Z1819,Z1819⟩,⟨Z2700,Z6516,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3747,Z7179,Z300⟩,⟨Z1293,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1293,Z1293⟩,⟨Z2040,Z5963,Z2040,Z2040⟩,⟨(R Z2991 u42 42),Z6686,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u12 Z586 12),(R Z4202 u84 84),(R Z7281 u118 118),(R u12 Z586 12)⟩,⟨(R u12 Z1397 12),(R Z5542 u38 38),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2312,(R Z6098 u70 70),Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6818,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4661 u42 42) u106 106),Z7582,(R u79 Z753 79)⟩,⟨Z1533,(R (R Z5687 u42 42) u106 106),Z1533,Z1533⟩,⟨(R Z2505 u104 104),Z6254,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3271 63),(R Z6923 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7080 u118 118),(R u1 Z91 1)⟩,⟨(R u22 Z1084 22),(R (R (R Z5141 u42 42) u96 96) u106 106),(R Z7818 u104 104),(R u22 Z1084 22)⟩,⟨(R u116 Z1854 116),(R Z5813 u38 38),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2806,(R Z6564 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R Z379 u24 24),Z3823,(R Z7200 u118 118),(R Z379 u24 24)⟩,⟨Z1309,(R Z5275 u84 84),Z1309,Z1309⟩,⟨Z2121,(R Z6003 u104 104),Z2121,Z2121⟩,⟨(R u63 Z3023 63),(R Z6723 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4422,Z7338,(R u79 Z657 79)⟩,⟨Z1424,(R (R Z5566 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2347,(R Z6144 u104 104),Z2347,Z2347⟩,⟨Z3201,Z6838,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4773 u84 84) u96 96),(R Z7625 u118 118),(R u79 Z788 79)⟩,⟨(R Z1627 u24 24),(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),Z6330,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R Z6960 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3647,Z7113,(R u12 Z146 12)⟩,⟨(R u88 Z1161 88),(R (R Z5165 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1907,(R (R Z5840 u42 42) u106 106),Z1907,Z1907⟩,⟨Z2862,(R Z6596 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z450 65),Z3863,Z7233,(R u65 Z450 65)⟩,⟨Z1330,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1330,Z1330⟩,⟨Z2223,(R Z6035 u70 70),Z2223,Z2223⟩,⟨Z3074,Z6747,Z3074,Z3074⟩⟩,⟨⟨Z703,(R Z4522 u96 96),Z7412,Z703⟩,⟨Z1482,(R Z5606 u96 96),Z1482,Z1482⟩,⟨Z2388,Z6183,Z2388,Z2388⟩,⟨(R u63 Z3233 63),(R Z6876 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4851 u96 96),(R Z7653 u104 104),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1735 u38 38),(R Z5743 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),Z6428,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R (R Z6980 u70 70) u118 118),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7018 u70 70) u104 104),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R (R Z4883 u42 42) u106 106),Z7693,(R Z965 u84 84)⟩,⟨Z1797,(R (R Z5770 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u116 Z2679 116),(R Z6485 u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R (R Z7156 u104 104) u118 118),(R u1 Z206 1)⟩,⟨Z1273,(R Z5231 u84 84),Z1273,Z1273⟩,⟨Z2015,Z5869,Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6654,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4024 u42 42) u106 106),Z7260,(R u79 Z551 79)⟩,⟨Z1375,(R (R Z5492 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2273,(R Z6072 u70 70),Z2273,Z2273⟩,⟨Z3116,(R Z6777 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z741 15),Z4626,(R Z7481 u118 118),(R u15 Z741 15)⟩,⟨(R u22 Z1511 22),Z5648,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2465,Z6220,Z2465,Z2465⟩,⟨(R u127 Z3258 127),(R Z6908 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R Z7051 u118 118),(R u1 Z43 1)⟩,⟨Z1063,(R Z5072 u84 84),(R Z7739 u118 118),Z1063⟩,⟨Z1825,(R (R (R Z5797 u38 38) u42 42) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2719 49),Z6532,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3760,Z7184,(R u79 Z331 79)⟩,⟨Z1297,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1297,Z1297⟩,⟨Z2050,Z5981,Z2050,Z2050⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨(R u12 Z590 12),(R Z4214 u84 84),(R Z7292 u118 118),(R u12 Z590 12)⟩,⟨(R u12 Z1402 12),Z5548,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2326,Z6104,Z2326,Z2326⟩,⟨Z3175,(R Z6822 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z758,Z4678,Z7587,Z758⟩,⟨(R (R Z1548 u86 86) u96 96),Z5698,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z6927 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7097,(R u1 Z104 1)⟩,⟨(R u22 Z1094 22),(R Z5148 u38 38),(R Z7844 u118 118),(R u22 Z1094 22)⟩,⟨(R u116 Z1864 116),(R (R Z5818 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3831,Z7217,Z406⟩,⟨Z1318,(R (R Z5281 u38 38) u84 84),Z1318,Z1318⟩,⟨(R Z2131 u106 106),Z6010,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,(R (R Z4442 u42 42) u106 106),Z7357,Z669⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5570 u42 42) u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2358,Z6152,Z2358,Z2358⟩,⟨Z3213,(R Z6846 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4777 u42 42) u84 84) u106 106),Z7633,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1631 u24 24),(R (R Z5723 u38 38) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6344 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z6965 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3661,Z7118,(R u12 Z159 12)⟩,⟨Z1181,(R (R Z5174 u42 42) u106 106),Z1181,Z1181⟩,⟨Z1919,(R (R Z5844 u42 42) u106 106),Z1919,Z1919⟩,⟨(R Z2883 u24 24),Z6608,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u12 Z460 12),Z3873,Z7239,(R u12 Z460 12)⟩,⟨Z1334,(R Z5303 u84 84),Z1334,Z1334⟩,⟨Z2235,(R Z6042 u70 70),Z2235,Z2235⟩,⟨(R Z3095 u52 52),Z6752,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z710,(R Z4538 u96 96),(R Z7427 u104 104),Z710⟩,⟨Z1492,(R (R Z5610 u42 42) u106 106),Z1492,Z1492⟩,⟨(R Z2395 u106 106),Z6191,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3238 63),(R Z6885 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z915 u86 86),(R Z4859 u38 38),Z7662,(R Z915 u86 86)⟩,⟨(R Z1759 u106 106),(R Z5750 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2606 49),Z6436,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3437,(R Z6987 u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R (R Z7029 u70 70) u118 118),(R u65 Z29 65)⟩,⟨Z973,(R (R Z4888 u42 42) u106 106),Z7700,Z973⟩,⟨Z1808,Z5775,Z1808,Z1808⟩,⟨(R u116 Z2687 116),Z6493,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3729,Z7166,(R u65 Z237 65)⟩,⟨Z1285,(R Z5237 u84 84),Z1285,Z1285⟩,⟨(R Z2025 u104 104),Z5918,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6667 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4142,Z7267,(R Z562 u76 76)⟩,⟨Z1382,(R (R Z5525 u42 42) u106 106),Z1382,Z1382⟩,⟨(R Z2289 u106 106),(R Z6080 u70 70),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3127 63),Z6788,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4646,(R Z7571 u104 104),(R u79 Z745 79)⟩,⟨(R u22 Z1515 22),(R Z5659 u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2478,Z6231,Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z6912 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3587,Z7060,(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R Z5118 u38 38),(R Z7761 u118 118),(R Z1070 u86 86)⟩,⟨Z1833,(R (R (R Z5801 u38 38) u42 42) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2744 113),(R Z6543 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3764,Z7190,(R u79 Z341 79)⟩,⟨Z1301,(R (R Z5266 u84 84) u96 96),Z1301,Z1301⟩,⟨(R Z2054 u38 38),Z5987,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3012 u106 106),(R Z6714 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4238 u84 84),Z7302,(R u15 Z622 15)⟩,⟨(R u12 Z1406 12),(R Z5553 u38 38),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2330,Z6120,Z2330,Z2330⟩,⟨Z3188,Z6828,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z762 15),Z4710,(R Z7595 u118 118),(R u15 Z762 15)⟩,⟨Z1553,(R Z5709 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2525 113),(R Z6288 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6935 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7105 u118 118),(R u65 Z118 65)⟩,⟨Z1129,Z5153,Z1129,Z1129⟩,⟨(R Z1893 u38 38),(R (R Z5822 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),Z6579,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3848,Z7222,(R u1 Z426 1)⟩,⟨Z1322,(R Z5288 u84 84),Z1322,Z1322⟩,⟨Z2189,(R Z6023 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6733,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z682,(R Z4470 u96 96),(R Z7375 u118 118),Z682⟩,⟨Z1465,Z5581,Z1465,Z1465⟩,⟨(R Z2372 u38 38),(R Z6164 u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3222,Z6851,Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4816,Z7638,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5729 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6405,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R Z6971 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3668,Z7122,Z174⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5179,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1955,(R (R Z5848 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6624 u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z502,Z3879,Z7243,Z502⟩,⟨Z1338,(R (R Z5424 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2240,(R Z6052 u70 70),Z2240,Z2240⟩,⟨Z3101,Z6756,Z3101,Z3101⟩⟩,⟨⟨(R Z719 u70 70),(R Z4550 u96 96),Z7433,(R Z719 u70 70)⟩,⟨Z1496,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1496,Z1496⟩,⟨(R Z2399 u106 106),Z6196,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3244 63),(R Z6890 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z926,Z4864,(R Z7669 u104 104),Z926⟩,⟨Z1765,(R Z5755 u38 38),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6444 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R (R Z6994 u70 70) u104 104),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z7004 u70 70),(R u1 Z8 1)⟩,⟨Z939,(R Z4870 u38 38),(R Z7680 u118 118),Z939⟩,⟨Z1783,(R (R Z5761 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6460,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3691,Z7132,(R (R Z191 u76 76) u84 84)⟩,⟨Z1257,(R (R Z5224 u84 84) u96 96),Z1257,Z1257⟩,⟨(R (R Z1975 u70 70) u118 118),Z5853,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6635 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3884,Z7249,(R Z510 u106 106)⟩,⟨Z1355,(R (R Z5466 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u12 Z2251 12),(R Z6062 u70 70),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3109,Z6763,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4596 u38 38) u42 42) u106 106),Z7443,(R u15 Z727 15)⟩,⟨Z1503,Z5630,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6207 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,Z7041,(R u1 Z36 1)⟩,⟨(R (R Z996 u24 24) u52 52),Z4900,(R (R Z7716 u104 104) u118 118),(R (R Z996 u24 24) u52 52)⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z6508 u104 104),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩⟩,⟨⟨(R u22 Z255 22),Z3742,Z7176,(R u22 Z255 22)⟩,⟨Z1290,(R Z5244 u84 84),Z1290,Z1290⟩,⟨Z2037,(R Z5956 u70 70),Z2037,Z2037⟩,⟨(R Z2988 u42 42),(R Z6682 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u12 Z580 12),Z4178,(R Z7274 u104 104),(R u12 Z580 12)⟩,⟨Z1392,(R Z5538 u96 96),Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6088 u70 70),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),Z6813,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4658 u42 42) u106 106),Z7579,(R u79 Z750 79)⟩,⟨(R u22 Z1520 22),(R (R (R Z5673 u38 38) u42 42) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2501 u104 104),Z6248,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3268 63),(R Z6920 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3596,Z7070,(R Z87 u70 70)⟩,⟨(R u22 Z1081 22),Z5137,(R Z7796 u118 118),(R u22 Z1081 22)⟩,⟨Z1848,(R Z5807 u38 38),Z1848,Z1848⟩,⟨(R u22 Z2766 22),Z6556,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z366,Z3774,(R Z7195 u104 104),Z366⟩,⟨Z1306,(R Z5271 u84 84),Z1306,Z1306⟩,⟨(R Z2105 u42 42),Z5996,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3017 u106 106),(R Z6720 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),Z4390,Z7332,(R u79 Z647 79)⟩,⟨(R u12 Z1413 12),Z5562,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2341,Z6136,Z2341,Z2341⟩,⟨Z3197,Z6834,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z767 15),Z4767,(R Z7613 u104 104),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5715 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R (R Z6944 u70 70) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7110,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R Z5161 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1901,Z5834,Z1901,Z1901⟩,⟨(R u127 Z2852 127),Z6587,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,Z7230,(R u65 Z446 65)⟩,⟨Z1327,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1327,Z1327⟩,⟨Z2217,(R Z6031 u70 70),Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z6743,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,Z4506,Z7391,Z692⟩,⟨Z1479,(R Z5600 u96 96),Z1479,Z1479⟩,⟨Z2382,Z6174,Z2382,Z2382⟩,⟨(R Z3228 u118 118),(R Z6868 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u22 Z876 22),Z4836,Z7646,(R u22 Z876 22)⟩,⟨Z1712,(R (R (R Z5735 u42 42) u96 96) u106 106),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6420,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3417,(R Z6976 u70 70),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7015 u70 70),(R u65 Z21 65)⟩,⟨Z960,(R (R Z4876 u42 42) u106 106),Z7689,Z960⟩,⟨Z1789,Z5767,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6474,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3701,(R Z7143 u118 118),(R u1 Z195 1)⟩,⟨Z1264,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1264,Z1264⟩,⟨Z1983,Z5863,Z1983,Z1983⟩,⟨(R u113 Z2943 113),(R (R Z6647 u104 104) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4010,Z7256,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1369,(R (R Z5489 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u12 Z2261 12),(R Z6067 u70 70),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3113,(R Z6772 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4621 u42 42) u106 106),(R Z7469 u104 104),(R u15 Z735 15)⟩,⟨(R u22 Z1508 22),(R (R Z5635 u42 42) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6214,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6905 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,Z7045,(R u1 Z40 1)⟩,⟨(R u22 Z1031 22),(R (R Z5064 u38 38) u84 84),(R Z7732 u118 118),(R u22 Z1031 22)⟩,⟨Z1820,(R Z5793 u38 38),Z1820,Z1820⟩,⟨(R u49 Z2701 49),Z6520,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,Z7180,(R u15 Z309 15)⟩,⟨Z1294,(R (R Z5258 u84 84) u96 96),Z1294,Z1294⟩,⟨Z2047,Z5964,Z2047,Z2047⟩,⟨Z2992,Z6687,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z4210 u84 84) u96 96),Z7283,(R u12 Z587 12)⟩,⟨Z1399,Z5543,Z1399,Z1399⟩,⟨Z2317,(R Z6099 u70 70),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6819,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4662 u42 42) u106 106),Z7583,(R u79 Z754 79)⟩,⟨Z1536,(R (R Z5688 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z6924 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7081,(R u1 Z92 1)⟩,⟨(R u22 Z1085 22),(R Z5144 u96 96),(R (R Z7825 u104 104) u118 118),(R u22 Z1085 22)⟩,⟨(R u116 Z1858 116),(R Z5814 u38 38),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u63 Z2814 63),Z6567,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3828,Z7201,(R u88 Z385 88)⟩,⟨Z1315,(R (R Z5277 u38 38) u84 84),Z1315,Z1315⟩,⟨Z2122,(R Z6004 u104 104),Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R (R Z6724 u70 70) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4426 u96 96),Z7339,(R u79 Z658 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5567 u42 42) u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨Z3203,Z6839,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z793 79),(R Z4774 u84 84),Z7626,(R u79 Z793 79)⟩,⟨(R Z1628 u24 24),(R (R Z5719 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z6332,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z6961 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3649,Z7114,(R u12 Z150 12)⟩,⟨(R u88 Z1162 88),Z5168,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1911,(R (R Z5841 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2873,Z6599,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z452 65),Z3864,Z7234,(R u65 Z452 65)⟩,⟨Z1331,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1331,Z1331⟩,⟨Z2224,(R Z6036 u70 70),Z2224,Z2224⟩,⟨Z3087,Z6748,Z3087,Z3087⟩⟩,⟨⟨Z704,(R (R (R Z4526 u42 42) u96 96) u106 106),Z7417,Z704⟩,⟨Z1483,(R Z5607 u96 96),Z1483,Z1483⟩,⟨Z2389,Z6184,Z2389,Z2389⟩,⟨(R u63 Z3234 63),Z6877,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R (R Z4852 u42 42) u96 96) u106 106),Z7655,(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1736 u42 42),(R Z5747 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2576 113),Z6430,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3433,(R Z6981 u70 70),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R (R Z7020 u70 70) u104 104) u118 118),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z4884 u42 42) u106 106),(R Z7695 u118 118),(R Z966 u84 84)⟩,⟨Z1798,(R (R Z5771 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u116 Z2681 116),(R Z6488 u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,(R Z7157 u104 104),(R u1 Z213 1)⟩,⟨Z1274,(R Z5232 u84 84),Z1274,Z1274⟩,⟨Z2016,Z5875,Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z6655,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4026,Z7261,(R u79 Z555 79)⟩,⟨Z1376,(R (R Z5493 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2274,(R (R Z6075 u70 70) u104 104),Z2274,Z2274⟩,⟨(R u116 Z3117 116),Z6781,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z742 79),Z4630,(R Z7488 u118 118),(R u79 Z742 79)⟩,⟨Z1512,(R Z5653 u96 96),Z1512,Z1512⟩,⟨Z2471,(R Z6226 u118 118),Z2471,Z2471⟩,⟨(R u127 Z3259 127),(R Z6909 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7052,(R u1 Z44 1)⟩,⟨Z1064,(R Z5093 u38 38),(R Z7746 u118 118),Z1064⟩,⟨Z1827,(R (R (R Z5798 u38 38) u42 42) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2738 113),Z6535,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3761,(R Z7186 u118 118),(R u79 Z334 79)⟩,⟨Z1298,(R (R Z5262 u84 84) u96 96),Z1298,Z1298⟩,⟨(R Z2051 u38 38),Z5982,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3004,(R Z6711 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z4218 u38 38) u84 84),Z7294,(R u12 Z591 12)⟩,⟨Z1403,Z5550,Z1403,Z1403⟩,⟨Z2327,Z6106,Z2327,Z2327⟩,⟨Z3177,Z6824,Z3177,Z3177⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4680,Z7588,(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1549 u96 96),Z5702,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2517 49),Z6276,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z7098,(R u65 Z115 65)⟩,⟨(R u22 Z1095 22),Z5149,(R Z7848 u118 118),(R u22 Z1095 22)⟩,⟨(R Z1866 u104 104),(R (R Z5819 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6574 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3832,Z7218,(R u1 Z411 1)⟩,⟨Z1319,(R (R Z5282 u38 38) u84 84),Z1319,Z1319⟩,⟨(R Z2133 u106 106),Z6011,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6730 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,Z4446,(R Z7360 u118 118),Z671⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5573,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2364,Z6156,Z2364,Z2364⟩,⟨Z3215,Z6847,Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4780 u84 84),Z7634,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5724 u38 38) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z6347,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z6966 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3663,Z7119,Z160⟩,⟨(R u88 Z1218 88),(R (R Z5175 u42 42) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1920,(R (R Z5845 u42 42) u106 106),Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u52 52),Z6610,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u12 Z470 12),Z3874,Z7240,(R u12 Z470 12)⟩,⟨Z1335,(R Z5307 u84 84),Z1335,Z1335⟩,⟨Z2236,(R Z6044 u70 70),Z2236,Z2236⟩,⟨(R Z3096 u52 52),Z6753,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z713,(R Z4542 u96 96),Z7428,Z713⟩,⟨Z1493,Z5611,Z1493,Z1493⟩,⟨(R Z2396 u106 106),Z6192,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6886 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z917,(R (R Z4861 u42 42) u106 106),(R Z7665 u118 118),Z917⟩,⟨Z1761,(R Z5751 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2607 49),(R Z6441 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3451,(R (R Z6990 u70 70) u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3514,(R Z7030 u70 70),(R u65 Z30 65)⟩,⟨Z978,Z4890,Z7704,Z978⟩,⟨Z1809,Z5776,Z1809,Z1809⟩,⟨(R u116 Z2690 116),Z6495,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R Z7168 u118 118),(R u65 Z238 65)⟩,⟨Z1286,(R (R Z5238 u38 38) u84 84),Z1286,Z1286⟩,⟨(R Z2027 u104 104),Z5931,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z6668 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u12 Z567 12),(R Z4146 u96 96),Z7268,(R u12 Z567 12)⟩,⟨Z1387,(R Z5532 u96 96),Z1387,Z1387⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6082 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z6791 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4649 u42 42) u106 106),Z7573,(R u79 Z746 79)⟩,⟨Z1516,(R Z5662 u96 96),Z1516,Z1516⟩,⟨Z2479,Z6232,Z2479,Z2479⟩,⟨Z3264,(R (R Z6915 u70 70) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z7061 u104 104),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R Z5120 u42 42) u106 106),(R Z7768 u118 118),(R Z1071 u86 86)⟩,⟨Z1836,(R Z5803 u38 38),Z1836,Z1836⟩,⟨(R u113 Z2745 113),(R Z6544 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,Z7191,(R u79 Z343 79)⟩,⟨Z1302,(R (R Z5267 u84 84) u96 96),Z1302,Z1302⟩,⟨(R Z2056 u38 38),Z5988,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3013,(R Z6715 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z631 15),(R Z4248 u84 84),(R Z7305 u118 118),(R u15 Z631 15)⟩,⟨(R u12 Z1408 12),(R Z5555 u38 38),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2331,Z6124,Z2331,Z2331⟩,⟨Z3190,Z6829,Z3190,Z3190⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4714,Z7596,(R u15 (R u12 Z763 12) 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6290,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z6936 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7106,(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),Z5156,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1894 u38 38),Z5824,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),Z6580,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,Z7226,(R u65 Z434 65)⟩,⟨Z1323,(R Z5289 u84 84),Z1323,Z1323⟩,⟨Z2191,(R Z6024 u118 118),Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z6736,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4478 u38 38),(R Z7378 u104 104),Z688⟩,⟨Z1470,Z5583,Z1470,Z1470⟩,⟨(R (R Z2373 u38 38) u42 42),Z6167,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3224 u118 118),(R Z6854 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4818,(R Z7641 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5730 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6407,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z6972 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z180,Z3670,Z7123,Z180⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5183,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5849 u42 42) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2912,Z6627,Z2912,Z2912⟩⟩,⟨⟨(R Z506 u76 76),Z3880,Z7244,(R Z506 u76 76)⟩,⟨Z1339,(R (R Z5436 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2241,(R Z6054 u70 70),Z2241,Z2241⟩,⟨(R u116 Z3105 116),(R Z6757 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z721 u70 70),Z4566,Z7434,(R Z721 u70 70)⟩,⟨Z1497,(R Z5621 u38 38),Z1497,Z1497⟩,⟨(R Z2400 u106 106),Z6199,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3247 63),(R Z6891 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z934,Z4866,(R (R Z7671 u104 104) u118 118),Z934⟩,⟨Z1770,(R Z5757 u38 38),Z1770,Z1770⟩,⟨(R Z2619 u52 52),Z6448,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3458,(R Z6996 u70 70),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36667 ok36667)
