import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8707854113463434182744) (lf 57349)) (node (lf 1826959) (lf 1117010363385823256) (lf 1826959) (lf 1826959)) (node (lf 118760746287240) (lf 1004384090159480844) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449960523) (lf 7748371182666264117268) (lf 7449960523) (lf 7449960523))) (node (node (lf 79174032212100) (lf 3490135) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433771) (lf 1080966172666970156) (lf 1433771) (lf 1433771)) (node (lf 102158438002440724053245970) (lf 1062972119954849848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 9002776810074652622884) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 900827138327379996) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 98961684168756) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 7231862342004387381256) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 828755796904312874) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945329673) (lf 95660598984728) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 1135043453861691456) (lf 565315) (lf 565315)) (node (lf 1585337443753328672) (lf 7231862344203410636812) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105535) (lf 990893080071340088) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3326259) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 9150395794262824747036) (lf 352291) (lf 352291)) (node (lf 8043708269824413548682) (lf 1004410478975811604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792478797) (lf 7969795161945964691476) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 1135017065582231596) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045651) (lf 1099000917913403462) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867061) (lf 8707691955289546227748) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 136352529055808) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542169) (lf 9298140896832749518900) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139091) (lf 97865662087176) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 8117540263416377835562) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 819754091852234776) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 9150566955237920948296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 97865930522636) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 7969939303522319876164) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 12215238790) (lf 8043699236229295472668) (lf 12215238790) (lf 12215238790)) (node (lf 121509793849541) (lf 14966620196) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 8707745989688981749780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720907) (lf 3441009) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 981902372551442476) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1062972121699680338) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 9002902910864219226148) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190542357) (lf 1116971880478343184) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1116994970222854202) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 108860778528776) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 120958225186866) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345243) (lf 1116994970222805016) (lf 14832345243) (lf 14832345243)) (node (lf 118211393167559) (lf 9298140911126400680014) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 8117450174931155845132) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 918833285130780716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1004411580500721714) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 9002956945263654748180) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 3375485) (lf 5301723147) (lf 5301723147)) (node (lf 101716973625493) (lf 7527172397661583638574) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 630578721601978376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 8117540260117842952228) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703364) (lf 1134986279256588304) (lf 98966516703364) (lf 98966516703364)) (node (lf 16980025501) (lf 113255335444544) (lf 16980025501) (lf 16980025501)) (node (lf 105181121517887267174711324) (lf 990866691792273416) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104664527069) (lf 9002893914660080746552) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188431) (lf 1135017065582231576) (lf 188431) (lf 188431)) (node (lf 48933166964745) (lf 1004379691844468744) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023655) (lf 945832894541742092) (lf 2023655) (lf 2023655)) (node (lf 3326229) (lf 129756868477016) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 1099008059235991656) (lf 155655)) (node (lf 2214830097) (lf 1117024657037197336) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 1004410478438940684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 8707601874500905631764) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960827576452) (lf 3391835) (lf 109960827576452) (lf 109960827576452)) (node (lf 1958063) (lf 5637668908) (lf 1958063) (lf 1958063)) (node (lf 120410953375891) (lf 14966882372) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 97867541135396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784712) (lf 107214598045750) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 900818887158333492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 7969732104954111623176) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283577) (lf 882798992432857130) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107210772) (lf 109955994976280) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 7748371178268217606156) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 9003074058645175894072) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (node (lf 3020201989) (lf 927827290380304412) (lf 3020201989) (lf 3020201989)) (node (lf 1679437) (lf 1004421474092253204) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 7231952420594004721684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 981896874993221676) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 1004423676739420234) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 107763145932836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 1117002671837872200) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 918834384642506806) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139035) (lf 7231952413996934955016) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 1062942977796407338) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 98961684070424) (lf 14698373275) (lf 14698373275)) (node (lf 918844288368394372) (lf 9298276015816687157320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 7305739392490930634764) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 9002956971651933814852) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 126456052433030) (lf 981870486714220572) (lf 126456052433030) (lf 126456052433030)) (node (lf 121509793849485) (lf 1062972118612672548) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399416012) (lf 9002902902068126203924) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112709673787525) (lf 3539313) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622771) (lf 1135026961187029036) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748167) (lf 1062972122370768988) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 918813493921415184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824107) (lf 918844280247222336) (lf 12550824107) (lf 12550824107)) (node (lf 51133398294557) (lf 909801898499457032) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227553884) (lf 9002956961756329164850) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506840682637) (lf 5637668888) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497927) (lf 1135024762163740756) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 108861046964236) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 118760812511306) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124075) (lf 1080962874132037676) (lf 128655344124075) (lf 128655344124075)) (node (lf 131405532717255) (lf 1004421476105519154) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 9002983966861419020308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 16443154597) (lf 963865983540953134) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 6567707497755597504520) (lf 8120901719) (lf 8120901719)) (node (lf 9150697582724241866934) (lf 990882084955062308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 981863889644453904) (lf 5838659603) (lf 5838659603)) (node (lf 16912957596) (lf 1135020364117164096) (lf 16912957596) (lf 16912957596)) (node (lf 139103053652125) (lf 6051198665889813790732) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872513900345131228) (lf 8117477220718175928376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319067) (lf 1080976068271767576) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 1004400582565707784) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 8707836057283482812428) (lf 8121032807) (lf 8121032807)) (node (lf 3391773) (lf 134155183489116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 918820090991181852) (lf 4362346521) (lf 4362346521)) (node (lf 129206509478091) (lf 1004421473555382284) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 765693307493105684) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 1966254) (lf 136347495432236) (lf 1966254) (lf 1966254)) (node (lf 1089988771729391762) (lf 1062972120760156228) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 8707664933691781955620) (lf 16577880275) (lf 16577880275))) (node (node (lf 88520417976457) (lf 112163272884288) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813337) (lf 9150503893848021368884) (lf 31339772813337) (lf 31339772813337)) (node (lf 136354006221000) (lf 9002749773083725561864) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284664) (lf 115460130095146) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 117653515894808) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9150512912042392404040) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 8707601870102859120652) (lf 843843) (lf 843843)) (node (lf 1958111) (lf 8117477227315245695044) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1409392645) (lf 1409392645)) (node (lf 15302295717) (lf 1116978477548437532) (lf 15302295717) (lf 15302295717)) (node (lf 59929625469003) (lf 1004396186398179364) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 828743702276407316) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 3178861) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376620322962) (lf 113255335444524) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327403610181) (lf 14967046232) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 882795693897973796) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 117653516222531) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 1116992771199598646) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 828737105206640648) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 107764085456946) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 900819985864507416) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1080976068271833164) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8117396131735627300876) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 990899677141106756) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 9150566931048665137180) (lf 7046897673) (lf 7046897673)) (node (lf 130305886822541) (lf 14966669354) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 120956211920916) (lf 7584211023) (lf 7584211023))) (node (node (lf 7526974222789667537028) (lf 3342709) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170901) (lf 810743596075876398) (lf 12148170901) (lf 12148170901)) (node (lf 119311441649815) (lf 6051162634893771505672) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 11006705700) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237060) (lf 810727102059282448) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16845856939) (lf 1080973869248479296) (lf 16845856939) (lf 16845856939)) (node (lf 6241820749) (lf 129751499767816) (lf 6241820749) (lf 6241820749)) (node (lf 139105067180253) (lf 1098976173398753330) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345237) (lf 136347495432216) (lf 14832345237) (lf 14832345237)) (node (lf 8486430125394151096454) (lf 1117024657037197396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820014244) (lf 8707773006888699510796) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326221) (lf 8707854105766852788298) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1677795335) (lf 3195219) (lf 1677795335) (lf 1677795335)) (node (lf 24741897609229) (lf 900819985864507436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998050958) (lf 1004410481391730744) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 1098959680724336660) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3539327) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 9298140893534214635566) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 81372987424776) (lf 5973385289) (lf 5973385289)) (node (lf 70926621122665) (lf 9003074047650059616292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 85764859985944) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 136347495596096) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 81373255860236) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007735) (lf 12348883000) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 1117005965339246616) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 9127321608) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 1098955282677825548) (lf 7584161865) (lf 7584161865)) (node (lf 3408159) (lf 8117540285406610391122) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 1138823) (lf 1138823)) (node (lf 532513) (lf 783712101364776988) (lf 532513) (lf 532513)) (node (lf 129206375243915) (lf 1099000914021089292) (lf 129206375243915) (lf 129206375243915)) (node (lf 9224444023324234301610) (lf 7231925398996240449556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 109956800512044) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 1004418178912763974) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 7748461263454904713252) (lf 16309182643) (lf 16309182643))) (node (node (lf 720655664502898824) (lf 13086916672) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 963869282075836468) (lf 3825655833) (lf 3825655833)) (node (lf 12765561280206010400794) (lf 93467615510536) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410180837560) (lf 129753781469226) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10537361555) (lf 138546786959384) (lf 10537361555) (lf 10537361555)) (node (lf 97926681079912863791333380) (lf 1117002666804412488) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 93467883945996) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 120959433146436) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 12282355847) (lf 8855337961075482624028) (lf 12282355847) (lf 12282355847)) (node (lf 51132458639373) (lf 1004411579561197604) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 7748515297854340235284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 119852807913516) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 15839518828) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205941) (lf 108862657576996) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 810727101253746704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475188) (lf 927841584434233398) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029609626) (lf 7748515291257270468616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 111062620389426) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 963870381587218456) (lf 10537361557) (lf 10537361557)) (node (lf 47834057990151) (lf 963883575726997582) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 7305793435686459179020) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1098986069003403332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3424585) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 1116988373152940076) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1062972119015325738) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 7969939277134040809492) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702322573461) (lf 900815587818078254) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 7305541231908302716936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 8117513238520078680100) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 837748701165731856) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 981896874993221696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 9002956938666584981512) (lf 6241755165) (lf 6241755165)) (node (lf 17249050869) (lf 7969876246530466807864) (lf 17249050869) (lf 17249050869))) (node (node (lf 270359) (lf 963880277192015896) (lf 270359) (lf 270359)) (node (lf 48933166964805) (lf 9298276025712291807322) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 9396092940) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 129756465823826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4899151881) (lf 3424597) (lf 4899151881) (lf 4899151881)) (node (lf 1351139264859242508) (lf 1080963973643681836) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 50033618231379) (lf 1004418177973239864) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706664) (lf 93469494558756) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 13086916632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639155) (lf 7896026217641687826484) (lf 12416639155) (lf 12416639155)) (node (lf 48933972287513) (lf 9002677715489687502856) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445950812216) (lf 7231952432688632627242) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759301653) (lf 85767544340504) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 1135024762163740736) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 9002677717688710758412) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 8117513249515194957880) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 136347495596056) (lf 1826971) (lf 1826971)) (node (lf 972888033719779464) (lf 1004421473286946824) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 6789140490831622602772) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 9003002015344788996178) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 9003002018643323879512) (lf 90117)) (node (lf 8191210140627507527822) (lf 1135024762163740696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1004392886252634124) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 7969732111551181389844) (lf 8255266891) (lf 8255266891))) (node (node (lf 900799099506311300) (lf 3539287) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 109955995140140) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 1099000916973879352) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 6789203550022498926628) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 13086752812) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12282388631) (lf 963869282075672628) (lf 12282388631) (lf 12282388631)) (node (lf 66526426767385) (lf 7305649318299359805448) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905775554745) (lf 8707691958588081111082) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48932092846101) (lf 98959536521240) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 7600977402648716738632) (lf 581699) (lf 581699)) (node (lf 193522637176864) (lf 7305649320498383061004) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056439) (lf 9003002001051137835064) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 819740898383806492) (lf 417827) (lf 417827)) (node (lf 8634004080183119200394) (lf 1004411578487455764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478765) (lf 801722104512135188) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624369291) (lf 3228003) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 927853678659469356) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 14966931530) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 9002839860469435924516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570256915) (lf 138551552344128) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023605) (lf 9150666023434607001652) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 7748434226463977652232) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 972870984980430890) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 98960341893144) (lf 14698111123) (lf 14698111123)) (node (lf 125907571875973) (lf 9298140907827865796680) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 801717706465624076) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 8117513256112264724548) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 15436529838) (lf 9298077833243826683932) (lf 15436529838) (lf 15436529838)) (node (lf 130305886871749) (lf 1004418176631062564) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 9002893894868871446548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864341) (lf 1080981565829988396) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1099000918718709842) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004498612) (lf 111061680865316) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801155093) (lf 702640712344371216) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949035) (lf 900822185693216826) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 891787499989942280) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 11946229810) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805813397) (lf 109955995140120) (lf 10805813397) (lf 10805813397)) (node (lf 127007486189767) (lf 981902372551442516) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 882782499758440460) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1062958370959196230) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3391821) (lf 1171591) (lf 1171591)) (node (lf 90068884532267569981440010) (lf 927840484519739436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1504262753983479878) (lf 1004413779524010034) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16040911055) (lf 8117540251321749930004) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 3391869) (lf 5301723143) (lf 5301723143)) (node (lf 134702591025317) (lf 900815588623450158) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 8707493781512778776584) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 972867686445547556) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 7527172381168909221904) (lf 1237015) (lf 1237015)) (node (lf 12483723420) (lf 963883575726948416) (lf 12483723420) (lf 12483723420)) (node (lf 139103053766861) (lf 9003001974662858768392) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980549869) (lf 108863999754296) (lf 16980549869) (lf 16980549869))) (node (node (lf 516119) (lf 112155823800344) (lf 516119) (lf 516119)) (node (lf 57729259986953) (lf 1004384089891045384) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892551) (lf 9002956940865608237068) (lf 1892551) (lf 1892551)) (node (lf 3375385) (lf 134154915053656) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 1135039055815114776) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 1004411577950584844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 6567806583544469602324) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 117653516058668) (lf 16040452267) (lf 16040452267)) (node (lf 133605092909203) (lf 1004418178778546244) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 7969795170742057713700) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971768328) (lf 107214866481210) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 9150485879449511854132) (lf 1515577) (lf 1515577)) (node (lf 14564376776) (lf 8117306057544056471560) (lf 14564376776) (lf 14564376776)) (node (lf 136905641107641) (lf 108863060230186) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252196339615170568) (lf 112155286667288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 9150503904843137646664) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 7969732107153134878732) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 108864805060676) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 6778363941) (lf 85767544635420) (lf 6778363941) (lf 6778363941)) (node (lf 51132458688581) (lf 1004423673115541524) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 101165002326036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143932939) (lf 3178857) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376620331187) (lf 1080976068271767596) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51133264076869) (lf 1062972121162809418) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 7748515306650433257508) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 112155823800355) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 927841584031465526) (lf 4362543129) (lf 4362543129)) (node (lf 138003407855819) (lf 101164197019656) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1098971775352242218) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 963869282075574296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 927853679062138956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 101164465455116) (lf 1990851) (lf 1990851)) (node (lf 1056833) (lf 8117540277710028996676) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 1080949679992766492) (lf 3825508361) (lf 3825508361)) (node (lf 130305886871693) (lf 1099000915631702052) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 909808495569223700) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479126669) (lf 3178869) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740197) (lf 1117024657037197356) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 1099000919389798492) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147507) (lf 115459727441956) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980840616371656237074) (lf 79170474704912) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550824091) (lf 927851479636181056) (lf 12550824091) (lf 12550824091)) (node (lf 68725718605901) (lf 118756383326216) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025498824900700) (lf 9002983983354093436978) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14832378013) (lf 117653516058648) (lf 14832378013) (lf 14832378013)) (node (lf 127008023109831) (lf 1080983764853276756) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 891789699013197836) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 120959835799626) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3440975) (lf 1630343) (lf 1630343)) (node (lf 128654538793098) (lf 1116991671687872556) (lf 128654538793098) (lf 128654538793098)) (node (lf 113813078204559) (lf 1062972119552196658) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 990873288862040084) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 16443154581) (lf 981880382318870574) (lf 16443154581) (lf 16443154581)) (node (lf 5973401625) (lf 6789068426640514777096) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 9003001990056021557284) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1116971880478834704) (lf 5838921751) (lf 5838921751)) (node (lf 16912908444) (lf 117653516222528) (lf 16912908444) (lf 16912908444)) (node (lf 138553297944780) (lf 6272559594774731063308) (lf 138553297944780) (lf 138553297944780)) (node (lf 1056891) (lf 115461069619256) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 1117004865827602456) (lf 1319063) (lf 1319063)) (node (lf 57730333745161) (lf 1004403881100640264) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274569) (lf 990868890815528972) (lf 7047274569) (lf 7047274569)) (node (lf 3490077) (lf 15838576744) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 1138821) (lf 1138821)) (node (lf 270361) (lf 85767544471580) (lf 270361) (lf 270361)) (node (lf 113813212455051) (lf 1004423672578670604) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 8707628896098669903892) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3408225) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 138546787123244) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 1099000917779185732) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 9002812838871671652388) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 113262784528448) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 9298077846437966217268) (lf 4362543159) (lf 4362543159)) (node (lf 16644776136) (lf 6789167505832317108232) (lf 16644776136) (lf 16644776136)) (node (lf 9445854497302812229816) (lf 118758665027626) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959660571) (lf 119852807585816) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 963880277192114248) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 9002749775282748817420) (lf 843811) (lf 843811)) (node (lf 1958079) (lf 8707773037675025088580) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 15302172804) (lf 1134992876326354972) (lf 15302172804) (lf 15302172804)) (node (lf 51132458688525) (lf 1004400584444756004) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824868412175078228012) (lf 8707691946493453205524) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1117005965339246636) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 14967079004) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 8707745998485074772004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013756563) (lf 117660831105108) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 1135007169977516086) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675210) (lf 8707691939896383438856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 918834384642424856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 1117004865827668044) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 828739304229896204) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634800) (lf 8707854102468317904964) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 162734700691492) (lf 9298140883638609985564) (lf 162734700691492) (lf 162734700691492)) (node (lf 130306960629901) (lf 1004418177033715754) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 9932963860) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443154611) (lf 9150395804158429397038) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164807) (lf 6272523563778688778248) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 129753378816036) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516339626131) (lf 810727103401459728) (lf 99516339626131) (lf 99516339626131)) (node (lf 16845856923) (lf 1117002666804314176) (lf 16845856923) (lf 16845856923)) (node (lf 8389369941) (lf 134149546344456) (lf 8389369941) (lf 8389369941)) (node (lf 16980599021) (lf 9003074055346641010738) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345229) (lf 138546787123224) (lf 14832345229) (lf 14832345229)) (node (lf 8486466154191170060422) (lf 1135039055815114836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 115458116829196) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 1062960569982451786) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1677860873) (lf 3277139) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964965) (lf 918834384642424876) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998018190) (lf 1004411580903374904) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657386792662171752) (lf 6567806592340562624548) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 107212047908880) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544570728498) (lf 819754092523339828) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8120901717) (lf 7748299118475156291592) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077785) (lf 97867943788586) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642887) (lf 85766202163224) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 138546787287104) (lf 516143) (lf 516143)) (node (lf 1135028616763637916) (lf 7748299120674179547148) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007727) (lf 129754720993336) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 117653516222488) (lf 1269911) (lf 1269911)) (node (lf 119310502125705) (lf 12818907144) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032777) (lf 9003074034455920082956) (lf 8121032777) (lf 8121032777)) (node (lf 3490079) (lf 8707836095766389784658) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 783712102706954268) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 1004392886789505044) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 7305712375291212873748) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 963880277192015916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 1004421477447696454) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 7969822192339821985828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 117660831105088) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 981883680853753908) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388745191374874) (lf 765686710423339016) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056315) (lf 134151828045866) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 95661806960664) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 1135017065582329928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 7969759128750899150860) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 13154189380) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 15503646895) (lf 9150485866255372320796) (lf 15503646895) (lf 15503646895)) (node (lf 59928551661581) (lf 1004413778584485924) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 7969876226739257507860) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64324987412517) (lf 131948912214060) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 16376389748) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461493) (lf 7969885242734605287460) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 79169132363792) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 9150512902146787754038) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956382669815962) (lf 8117450172732132589576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 9002920932959310135346) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230805) (lf 1080963973643681816) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 981897974504915022) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 7453367388276404027404) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 118760544075846) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 1135002771930857516) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464460) (lf 1099000916034355242) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194319) (lf 8117513229723985657876) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 95663149285422) (lf 12416622757) (lf 12416622757)) (node (lf 8191327264458147414166) (lf 7453115184498247565320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 945846088681275428) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516703378) (lf 900799095143661584) (lf 98966516703378) (lf 98966516703378)) (node (lf 12550840477) (lf 1080976068271767616) (lf 12550840477) (lf 12550840477)) (node (lf 8389369885) (lf 8117540244724680163336) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 8117450199120411656248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 981894675969933336) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 122606552866852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 134154512400466) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1135007169977434156) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 972882535221231672) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 7969759141945038684196) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 117660831105048) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 9150422829054728552500) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 6272631650169745866760) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 7305739408983605051434) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48929945346069) (lf 981870486713761816) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047669792) (lf 1117012562409111616) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1827023) (lf 6272631652368769122316) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 9002956965054864048184) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 138546787287064) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 1004423672310235144) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255283307) (lf 7231862348601457147924) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 1062964968028962898) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1062968266563846232) (lf 155653)) (node (lf 1318945) (lf 1117012562409111576) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 1004400582834143244) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 8117306064141126238228) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960357789828) (lf 3277145) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 112155286831148) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 1004411581708681284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 7231925407792333471780) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 107214061174830) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16577388723) (lf 981883680853590068) (lf 16577388723) (lf 16577388723)) (node (lf 103972048106303450790821912) (lf 7453223270889304653832) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775325369) (lf 9002839863767970807850) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48932092846089) (lf 100059182366744) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 918844280784126024) (lf 614467) (lf 614467)) (node (lf 193522637144096) (lf 7453223273088327909388) (lf 193522637144096) (lf 193522637144096)) (node (lf 2056431) (lf 1062950674377801784) (lf 2056431) (lf 2056431)))) (node (node (node (lf 873778601320824964) (lf 3359031) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1351717) (lf 900805692213428252) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 14966489108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722662957) (lf 8707664924895688933396) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624500363) (lf 3260771) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 112155823800364) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 1004418179181199434) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 7305793448880598712356) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 109956800512035) (lf 5570453523) (lf 5570453523)) (node (lf 3825639449) (lf 9298276004821570879540) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 8117369107938839773192) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 8707836073776157229098) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 900818886352863256) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311429) (lf 9150666034429723279432) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892547) (lf 9002812825677532119052) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 945863680867319876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 15436464262) (lf 927827290783072284) (lf 15436464262) (lf 15436464262)) (node (lf 112713566560397) (lf 1004421475165995044) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399416036) (lf 108861583835156) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112710479093899) (lf 3482023) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 1117010363385823276) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 1004423677678944344) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135041812513980596) (lf 7969903257133114802212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 79169132527632) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 927843783457488954) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869853) (lf 8707754990291166740488) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227619436) (lf 129754318340146) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 121506840682645) (lf 112155286831128) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 1080981565829988436) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 8707745985290935238668) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1098987168515031110) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 98961684070444) (lf 102816082649227) (lf 102816082649227)) (node (lf 1504262753983479822) (lf 14966734898) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16040911023) (lf 972858890352525332) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 918829987132964910) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 6051198663690790535176) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 8707836070477622345764) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 900799095949033488) (lf 3691192343) (lf 3691192343)) (node (lf 16912957620) (lf 981897974504865856) (lf 16912957620) (lf 16912957620)) (node (lf 121510733389981) (lf 1062924286098735112) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980549853) (lf 8707755016679445807160) (lf 16980549853) (lf 16980549853))) (node (node (lf 516111) (lf 963882476215304216) (lf 516111) (lf 516111)) (node (lf 57730333745221) (lf 1004392885984198664) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 8117540246923703418892) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 14764802140) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 286739) (lf 286739)) (node (lf 270365) (lf 1135043453861691416) (lf 270365) (lf 270365)) (node (lf 99740291233316286277107722) (lf 14966423564) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 6789167512429386874900) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3277149) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 119852807749676) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113218) (lf 1004421477313478724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 8117369123332002562084) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 900827140340645946) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 918833285667848244) (lf 35737953558581) (lf 35737953558581)) (node (lf 16644776150) (lf 738665112659066888) (lf 16644776150) (lf 16644776150)) (node (lf 141303956054201) (lf 891806191687614506) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107210760) (lf 113254932512792) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 9298077857433082495048) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 8117306059743079727116) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 8707755023276515573828) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 963856087936139292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551710789) (lf 1062972117538930708) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 7748461254658811691028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177462849682) (lf 1117004865827602476) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327672078421) (lf 1099000918181838922) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187076642734132) (lf 7969876235535350530084) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 1135019264605519907) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 100061195796534) (lf 8120705081) (lf 8120705081)) (node (lf 120410684874907) (lf 7969822176946659196936) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 101167015591986) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 1116991671687872536) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 963882476215369804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1089999768121016514) (lf 7748461250260765179916) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050873) (lf 8707836088069808390212) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 7046897701) (lf 1116978477548601372) (lf 7046897701) (lf 7046897701)) (node (lf 130306960629957) (lf 1004403883382341674) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399366860) (lf 115458653700116) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112710479093893) (lf 3277173) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740181) (lf 1135039055815114796) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1099008066416705644) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 118758262374436) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840614172431630340) (lf 1080943082922672144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16845856947) (lf 109956800512064) (lf 16845856947) (lf 16845856947)) (node (lf 51133398229021) (lf 120955406614536) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245805) (lf 9003001997752602951730) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312397) (lf 119852807749656) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489772093634) (lf 1117012562409111636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547813) (lf 111060070252556) (lf 16443547813) (lf 16443547813)) (node (lf 3260685) (lf 13556842570) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 128655344099466) (lf 1135006070465789996) (lf 128655344099466) (lf 128655344099466)) (node (lf 1071978770998051014) (lf 1098983324385181746) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 9003001981259928535060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 1080959575597416494) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 7231790284410349322248) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528440393833) (lf 1062939679261524004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 1134986279256752144) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 119852807913536) (lf 532543) (lf 532543)) (node (lf 121510666272924) (lf 6789068428839538032652) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056887) (lf 118759604551736) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 1135019264605519896) (lf 1319055) (lf 1319055)) (node (lf 12101532535098123534344) (lf 1004410478170505224) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642313) (lf 8707854071681992327180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 16375513192) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 981870486713892892) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 122604942589964) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 9002776801278559600660) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 1966224) (lf 918844280247222316) (lf 1966224) (lf 1966224)) (node (lf 8929206034056095482002) (lf 1004413780866187334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 7231952429390097743908) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 5637668899) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558553) (lf 927840484922605620) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 7231889363602151653384) (lf 1794139) (lf 1794139)) (node (lf 1121531563521802424) (lf 120957688315946) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6107144219) (lf 131948911886360) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115943860034904130) (lf 981894675970031688) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 6789167508031340363788) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 115461874925636) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 125356406513796) (lf 900805693018800156) (lf 125356406513796) (lf 125356406513796)) (node (lf 59928551710733) (lf 1004403882979688484) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 9002839851673342902292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3260781) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638579237) (lf 1135020364117164076) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 1564776) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 9002893903664964468772) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 136352529055828) (lf 14161240211) (lf 14161240211)) (node (lf 12416630964) (lf 9150485880549023481910) (lf 12416630964) (lf 12416630964)) (node (lf 8191345281055680184474) (lf 7305793433487435923464) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 108863597101106) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875818004) (lf 927841584031383576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47833655336967) (lf 1135019264605585484) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 8707691942095406694412) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 9003002007648207601732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 162734700527624) (lf 900815587817930796) (lf 162734700527624) (lf 162734700527624)) (node (lf 1062970472097464516) (lf 1004421475568648234) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 129752305074196) (lf 7449731119) (lf 7449731119))) (node (node (lf 918820095555379338) (lf 3375481) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 99517816152213) (lf 819750795330633774) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 6789032397843495747592) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 134151425392676) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 8043591143241168617488) (lf 99516339626117) (lf 99516339626117)) (node (lf 102816351084699) (lf 1135017065582231616) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 8117513223126915891208) (lf 6241820701) (lf 6241820701)) (node (lf 16980599005) (lf 107764488110136) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117288054694580748428) (lf 918844280247222296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 1135043453861691476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 118756651761676) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 118761349382226) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 100061195714604) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 1004413779926663224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 6789167521225479897124) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 13086752792) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 7379517383576880857140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 8117233999950018412552) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 801734199140040746) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 900805692213133336) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 981902372551442496) (lf 1564859) (lf 1564859)) (node (lf 138553297830044) (lf 666609717644263436) (lf 138553297830044) (lf 138553297830044)) (node (lf 974959) (lf 134152767569976) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 119852807913496) (lf 1269903) (lf 1269903)) (node (lf 119310502109321) (lf 14966390792) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 6272631656766815633428) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 9002984000946279481426) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 10805805200) (lf 810733699129049116) (lf 10805805200) (lf 10805805200)) (node (lf 129206509461643) (lf 1004400583371014164) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 97866467393556) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 1080973869248479276) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 1004423676470984774) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 8117396144929766834212) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 119859854393408) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 1116991671688134708) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191309338) (lf 8707628889501600137224) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615707) (lf 7969939289228668715050) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 95663149137944) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943859833552900) (lf 9150548940839411433544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 6789203536828359393292) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 129755526299716) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 15503581319) (lf 9298059818845317169180) (lf 15503581319) (lf 15503581319)) (node (lf 59929625468941) (lf 11006369828) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823949) (lf 8117450179329202356244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 136347495596076) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1004421478253002834) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 891802893152731172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496389) (lf 918813493921251344) (lf 15944596496389) (lf 15944596496389)) (node (lf 16644513974) (lf 9150666024534118629430) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 115460666966066) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361549) (lf 1116992771199516696) (lf 10537361549) (lf 10537361549)) (node (lf 98530627489893313900199942) (lf 1117005965339295822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 107761535320076) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 13288407110) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 58827026571307) (lf 98960341893164) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854107422429315212) (lf 1004403883919212594) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 945837292588253204) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3187075) (lf 3154255887) (lf 3154255887)) (node (lf 12416622741) (lf 1116988373153087534) (lf 12416622741) (lf 12416622741)) (node (lf 9076798002144061571222) (lf 76974940848136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 8707809048879858073636) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966046916740) (lf 79170474868752) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980074677) (lf 1117004865827602496) (lf 16980074677) (lf 16980074677)) (node (lf 68725718556701) (lf 972852293282758664) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050861) (lf 882806689014251576) (lf 17249050861) (lf 17249050861))) (node (node (lf 221207) (lf 1080973869248479256) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 122608834625599) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 134149814779916) (lf 1958119) (lf 1958119)) (node (lf 3277077) (lf 120960775323736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 102258876825644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 1004421476508172344) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 765702103586127908) (lf 17248952557) (lf 17248952557))) (node (node (lf 9346855575561) (lf 136352529055768) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639127) (lf 900818886352961588) (lf 12416639127) (lf 12416639127)) (node (lf 8120901705) (lf 6567779555349635563528) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 101166478721066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31338296188949) (lf 1116978477548142616) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806492703664705568800) (lf 1117024657037197376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 193522637176920) (lf 6567779557548658819084) (lf 193522637176920) (lf 193522637176920)) (node (lf 2105583) (lf 8117540271112959230008) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 981902372551442456) (lf 1826967) (lf 1826967)) (node (lf 972888033719779464) (lf 1062972116733624328) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 7305649324896429572116) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1098993765584797778) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 1098999263142936668) (lf 286725)) (node (lf 2214830105) (lf 1135026961187029016) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 1004403881369075724) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 738671709728833556) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960827576454) (lf 3359067) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433743) (lf 113254932676652) (lf 1433743) (lf 1433743)) (node (lf 133605361377491) (lf 1004413780731969604) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 7305712384087305895972) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 107214463828020) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16577388695) (lf 1116991671687970868) (lf 16577388695) (lf 16577388695)) (node (lf 136903762043081) (lf 90169080578056) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283609) (lf 107763548586026) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054144109948558278664) (lf 4295327768) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 680003) (lf 7896125307828606435400) (lf 680003) (lf 680003)) (node (lf 843877) (lf 90169349013516) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1098979471933636664) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 3557138469) (lf 918820090991345692) (lf 3557138469) (lf 3557138469)) (node (lf 8634058124478159274122) (lf 1004418175557320724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 9002812830075578630164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 963882476215304236) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 1004421477716131914) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 7453367401470543560740) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659219) (lf 109964249694280) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 900819985864589366) (lf 8120639541) (lf 8120639541)) (node (lf 121510733373595) (lf 9002812823478508863496) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 990885383489945642) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 918833285130780696) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878649893058) (lf 9298239987019668127816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 7231952416195958210572) (lf 1990891) (lf 1990891)) (node (lf 1056881) (lf 8707809066472044118084) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 15436529798) (lf 963856087936303132) (lf 15436529798) (lf 15436529798)) (node (lf 130306960629963) (lf 1004423674189283364) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218402152652) (lf 8117459186528457113620) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86321394720901) (lf 3506545) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363446580124630417428) (lf 1135024762163740716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12618104419557713690646) (lf 1099000919121363032) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1135043461982748852) (lf 909817291662245924) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 83417800140907063963435012) (lf 900799095143497744) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 9150566947541339553850) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718605909) (lf 111059801817096) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619420) (lf 134152364916786) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805813389) (lf 113254932676632) (lf 10805813389) (lf 10805813389)) (node (lf 127008023060679) (lf 1117010363385823316) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 9002893890470824935436) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 115462277578826) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3359055) (lf 1237127) (lf 1237127)) (node (lf 102266259726474) (lf 981883680853491756) (lf 102266259726474) (lf 102266259726474)) (node (lf 1504262753983447054) (lf 1004418177570586674) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040714415) (lf 8707836061681529323540) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 12148056213) (lf 927837186387722286) (lf 12148056213) (lf 12148056213)) (node (lf 5973401673) (lf 6272559592575707807752) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 9002983975657512042532) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 918813494458548240) (lf 5838675991) (lf 5838675991)) (node (lf 138550948823196) (lf 1117005965339246656) (lf 138550948823196) (lf 138550948823196)) (node (lf 139103053766813) (lf 1098953083654569992) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 111063023042616) (lf 16980484317) (lf 16980484317))) (node (node (lf 10551816850932691550222) (lf 981896874993221656) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 48933166948361) (lf 1004396184519131144) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161895) (lf 972854492306014220) (lf 7584161895) (lf 7584161895)) (node (lf 3490073) (lf 129757136912476) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 85766202294300) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 1004418175020449804) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 93468420816916) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 1425552) (lf 131948912050220) (lf 1425552) (lf 1425552)) (node (lf 981902380672499858) (lf 1004423676336767044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 801730900605157412) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 109964249595968) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 8043699249423435006004) (lf 3825655861) (lf 3825655861)) (node (lf 136354006221000) (lf 8707601867903835865096) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284696) (lf 111062083518506) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107194376) (lf 5637505048) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1728707) (lf 927851480038883400) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 738667311682322444) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 111063828348996) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 12080947332) (lf 981870486714056732) (lf 12080947332) (lf 12080947332)) (node (lf 42336231399437) (lf 1099000914557960212) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 8117396136133673811988) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376486105234) (lf 1135019264605519916) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 51133264076821) (lf 14966997074) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028083) (lf 8117450188125295378468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 117653516222499) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 1080963973643763766) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855771) (lf 8117396129536604045320) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 9002839868166017318962) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 100059853537304) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 981896874993287244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 7969822179145682452492) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 9002983993249698086980) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 7046733833) (lf 1134992876326518812) (lf 7046733833) (lf 7046733833)) (node (lf 121509793800333) (lf 1004410480452206634) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 118757188632596) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3309941) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170917) (lf 1135043453861691436) (lf 12148170917) (lf 12148170917)) (node (lf 135804250415303) (lf 5460866824533992112136) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 120957285662756) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371454885892) (lf 1116971880478507024) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550758555) (lf 981894675969933376) (lf 12550758555) (lf 12550758555)) (node (lf 68725718605853) (lf 9127657480) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 1062947375842918450) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506572181645) (lf 131948912050200) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 1135026961187029076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369543845) (lf 8117477196528920117260) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 129755928952906) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1140924423) (lf 3162451) (lf 1140924423) (lf 1140924423)) (node (lf 1053944579064422538) (lf 100059853537324) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 999912930287337614) (lf 1099000916571226162) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186217) (lf 1062930883168501780) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 1135002771931168814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 7453151213295266594824) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440295513) (lf 1098968476817358884) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642899) (lf 9298140877041540218896) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 131948912214080) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 7231790286609372577804) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 120958627840056) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 113255335444504) (lf 1564833) (lf 1564833)) (node (lf 119310502125765) (lf 1004411577682149384) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121098345) (lf 1062926485121990668) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 134156257230956) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1597573) (lf 1597573)) (node (lf 270353) (lf 1134992876326191132) (lf 270353) (lf 270353)) (node (lf 120410282221707) (lf 1062972117002059788) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 6789203541226405904404) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 927851479636181036) (lf 1466419) (lf 1466419)) (node (lf 51133264076883) (lf 14966898758) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 101166076067876) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715081) (lf 5637693504) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 8043708256622689763380) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 7305676339897124077576) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315055288) (lf 11409358890) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107389979) (lf 136347495268376) (lf 6107389979) (lf 6107389979)) (node (lf 97926090784102505085681668) (lf 1080973869248577608) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 7453250294686092181516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 118760409858116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513796) (lf 8043681221830785957916) (lf 125356406513796) (lf 125356406513796)) (node (lf 59929625468997) (lf 1004410480049553444) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 107762072190996) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000833945388945089052676) (lf 3309933) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579221) (lf 117653516222508) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 1826920) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028021) (lf 7453376408669798318116) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 79167790186512) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475188) (lf 9150503894947532996662) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675162) (lf 107761266884616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 9002902918560800620594) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875817996) (lf 100061195714584) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630687948871) (lf 9298140910026889052236) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 9002839847275296391180) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 1062957271447568452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064702472) (lf 95663149137964) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 990904631520952460) (lf 1004423674591936554) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 134150351650836) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095354028164) (lf 3424633) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573477) (lf 837765193840148526) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 7231754255613330292744) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 7969939285930133831716) (lf 16712130803) (lf 16712130803))) (node (node (lf 810733704834072708) (lf 9150395787665754980368) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109979) (lf 112155823800384) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369933) (lf 8707809033486695284744) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 7748515317645549535288) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 109956800512024) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 120955675049996) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 120960372670546) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899086345) (lf 3342675) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 963870381587218476) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 14966784056) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 7453250307880231714852) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 109964249595928) (lf 13892968591) (lf 13892968591)) (node (lf 11437512784544570728470) (lf 819754093865517108) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 66526426865737) (lf 8707529810309797806088) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 9002812842170206535722) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963870385950048390) (lf 918820090991050776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 1117010363385823296) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 8707529812508821061644) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899582) (lf 7969939296925250109496) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1564827) (lf 131948912214040) (lf 1564827) (lf 1564827)) (node (lf 118760746303684) (lf 1004418174752014344) (lf 118760746303684) (lf 118760746303684)) (node (lf 1925227) (lf 6567779561946705330196) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 990907373722501202) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 810733700471226396) (lf 303139) (lf 303139)) (node (lf 8634058124478226456770) (lf 1004403881905946644) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722712109) (lf 7748434233061047418900) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 1117002666804314156) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995625029) (lf 1062972120894373958) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 828752498369429540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 131954482479168) (lf 3422724115) (lf 3422724115)) (node (lf 4362543157) (lf 1135006070466052148) (lf 4362543157) (lf 4362543157)) (node (lf 121510733439179) (lf 7453286321284087955464) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 945849387216158762) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 1116988373152940056) (lf 14698127515) (lf 14698127515)) (node (lf 125907840344261) (lf 8855419050058031251528) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 7231925394598193938444) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 134153572876356) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 15503646855) (lf 918820091528314908) (lf 15503646855) (lf 15503646855)) (node (lf 12249124504285601153036) (lf 12819136548) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 882786897804951572) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017453136398098436) (lf 3408241) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638464533) (lf 138546787287084) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 1004423677276291154) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513076) (lf 8707755005684329529380) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 79170474541072) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513972) (lf 102260219052090) (lf 16644513972) (lf 16644513972)) (node (lf 6241869909) (lf 9002893888271801679880) (lf 6241869909) (lf 6241869909)) (node (lf 70926889558109) (lf 118759201898546) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121506572230797) (lf 102258876825624) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 1135020364117213262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 7748515293456293724172) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 900818886352863276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 1004410480989077554) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 8707809040083765051412) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3219847) (lf 5301739535) (lf 5301739535)) (node (lf 16443187381) (lf 1135002771931004974) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061472918) (lf 8117197971152999383048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 9002956954059747770404) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 1116971880478670864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980074653) (lf 1135019264605519936) (lf 16980074653) (lf 16980074653)) (node (lf 68725718491165) (lf 8707836055084459556872) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050845) (lf 8707746009480191049784) (lf 17249050845) (lf 17249050845))) (node (node (lf 221199) (lf 1117002666804314136) (lf 221199) (lf 221199)) (node (lf 57730333745223) (lf 129757338239039) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 7969939272735994298380) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 14496366680) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360147564766552078) (lf 102260219002924) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 102158438020456222141603906) (lf 1004423675531460664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541484) (lf 8707628904894762926116) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143082815497) (lf 107212853215260) (lf 18143082815497) (lf 18143082815497)) (node (lf 16577405111) (lf 918833285130879028) (lf 16577405111) (lf 16577405111)) (node (lf 5973286937) (lf 6789140484234552836104) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 7969822195638356869162) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759285257) (lf 1134992876326060056) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320480) (lf 1135039055815114816) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 193520221224992) (lf 6789140486433576091660) (lf 193520221224992) (lf 193520221224992)) (node (lf 2105567) (lf 972878681561825336) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 1080981565829988376) (lf 1564815) (lf 1564815)) (node (lf 118760746303624) (lf 1099000913752653832) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742763) (lf 90169885884436) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 990910672257384536) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p32719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c11951578b4a007412251558f5616028a4c7ab09ea15540a09135214245228a9d1390cfd45468a8849b096a12c471c5151a2a212a42528e3aa2a3396425e8fa0a20b45441959104a2a3270c18c8b2689230e3c248514f8aaa44828a6c0412222452e2cc8232a293082c0c981b4a28f12a47d15145834e039c10151438f4613cc2aa91352283083489fc89d036a1fb642187eca2430864890513d832e1c8c89dc4790a3544268848eab1bf6128c75743ad80860eb2284c5790a1144e632c86570b5944de44a88d791b2235a89ac20d0aaa1602899c33106360cb44d7513180be44be01f80809aab173c6aa512d90322112895ce431f5e12747d451299cda3ed42538ff8a24f1dec3c1876896630e0401c814d21c20e6a248c699092126f659889bca24b30bc66184a71925124609b849092d727e4039896aa2471ebc843910d0b5944863d58581211e1b1a28cc19508f2146282dc04920b5447e020911d80be0202406c83510192cc6195831916610ebe02783ae937b26f418989d0a23704b42495119802e00740405117a21a444288ac01b0101444e2bc850ca223017c123510f8aee15e4246510d8bc217743ca429b84460a6a885c38f025a1242884d1091c02127c70251098972129c76c50878f5e421a883c38f092144164d883131385440e2e48232a20300fc04250ff81ba09fa6f6c617014a09b26e7d0ff1b81371633286610b5914162618504872f0e041cb4dc184420234130480584ea20126ddcdbb1b8a37042168dec9b8b36ec6e7842b1b89373e2188dbb9ba2373c21b8dbaa1ff40e43e44e0d9a2638340c08efea1fb012c0ab50fb8f061de438b50f986ea1a2c34783589f6710cc2178fb2a1ef00d487ac5bb0739201621d85bb0bfe0e04110808d006a0984402839c909b223c42650f38b9e08d60278234a1e3173435f50ef824200dc16284a920ae4146828814c8fbf223c3ef50ed808e08ba875c3310d5143a60238236a1cf17143b186bea1cb1d9436050e3870210e40d8905f2106438642787e1906a1f826b1c7850ef2172433f4d55809e08ca69dcd551ac6129469d50df8b42168c39b50dd8b36167439b501d8bc6407286dc4f30b0143663cd871d0c4e152c3a4867511c6239445f437f8f3a0db410c837ea1af194c3148674a1ab1e9c2c150d385da4302868c5bd0bfe0884046906f04be433e81c87f6a19b1a1425a811f029a0a6c40c87daa19703643d68794a1930e2c2bd857907a9431e0c084b502994316049825e9033237440c50c385c243060258234a17f03b408c50bd826e125217ac37105e942ee017839900f61f163e28846a173139427589e2a0170db480550b7805e0e6285ac38b00ca03dc1ea50b380d642c61448244a15f0be480e50ad89ca13ac4fd42a9804a40841548308a1573e5c21d8dd4a153026c21050a7833e066c21050a58af2193401281990405204e41b81ff91da204a0f7c1ef03fe0462851c5830366428644987e991ca1fa281ed03d10cd036639387250b59035606a801301b1427e04d8422a137427c7ce909b1f1d427e84f842f085a376a84fcfcf0876373284ec1950a39426e21a842d1b7911c62bd80f708e1426604d8424a12f425c7ce84391bb5425e21b843d1b7942566eb8fe708763e62849c219201642462c1908f907e226644d8898a11b011c119508b8e46065c1a2508986ea1ccc843c6570f2942162bb83750e6a1e52839c59720e618ca841c2bd097a047c0a748df86560c6459447c591be1f12840c113010141fe095804520fb07340ab47198e561e5238ac7190ef61c5283dc1d301ad41e63d78768a0ef21ec47687e2a0eb1d0421e8632a0e722c446e889ea0e31d0425d86aaa0df087c0198277045941b62fe8630a0d700f408980d2a0d317fc13a8630a0cf0d3c1015065873218cc830c8491167234c4594111838e04440674805a0c220123dec7bd119a1aaa831c6e702ea0c2242dc85b20c32374422505f8b7e00e425e839ca0bb16ac2ce905b889e0eba82cc4a90242053a82bc5c1058a08b282ac6e702ea1372829c20d03ce16043f788ed112141463fe87dd91761f72827c1e7111223943f8504d80920eaa825c1b1087a02fa0b0c7290a6d056e0b0801502b5022604c80ce810f02240088086a08f0e3482350498bfa10c431950478c2e0294211504581320a0413550438252049c10144718cce11c21d4c389075141062bd847090af223c42b5029a052201281fc7770cee23ac81ec8ed117940ee46e885a90a30e241d747b78f6e2142432c8c510c921761c4885c9cef17fc2fe8e76a0732374402503785ba0cfa81ac01f02bd001e00380030bfe097a439c7bd10e522b622683ae8f731ee4456503385ce08ba40ec7bd1039214e3dc8852a0630b84117502f87120eb2816c7c1101540ae319885b20532374458485d8b960eba3e0c7c110b9206e40d880791a6201a813c10b204b225c3eac8c50fa9408e10d80c703a919360b7817300491926326859b0c9140860b8816d0049407e394819f0a6d40760358246a03715dc207847083cb07940ef871f068e1d2480cc82d11da2382363c36d06fd1b06363859d0d81405e27a84f309ca28027bbcf77092e12ac7ab4f779eb2127c7bb50158336067c2125013896e127c7bd501185f20ce2807c06300ce080a806c049088a0eba805c21906f9) (ReplayFast.packedGroup 6 0x32c56991db04b63c646ccc2771b31366e0cb8723068d2c766cd82771e492c4658e8b10a3bf065c28e51dd80be09128edc26904ce37b431b80c508b547668c88582a3af171c1d351d58f3e1b1a8e9c5c9046147460cf8538a39f178c1e951cd83aa472e0fa8118a393093c6a84b23906a239a33ccb23160e1ea410c86c7107e2264583821916461ea433c8584a38f103c29c51b1841a46c28e2c413014d468e2078470a3431e6c8d19188a0e31c7c838865304b622f40ff882d234209f20f2c71f0e92079447081ff04f9470e0d487350a7147061e0846ea1ff05040da49ad878211cc3c584de8cf343fc4d646738cf21dbc33951bf841646f28d1c893112e22ec46191a2a37b1ea436351bb821601cc4d651a38e921dcc33a4b0b964a2c7458891a30c7e2c2c14791b98cba19fa8d1c29516172c945108a6b163a2c442b4835f15f6086c0658b0b0c7e116c22f8ded21e60a34569825b1cf12c2e583821914d61eac363883703fe20fc44c8b23237204648dd91a3161546ee583807f135a0cfc117832b1d2d46e606d80eb15a6194c12d827ca36f1f5c41f4b1d960e086484885511639468e8d18584a36b1eac36351b3808208da8d8d189214342840db48179132205a848c7ab21221b1a8d7c8c30ced46ae0c981b6944328848d58555163946ae8d589aca35b026c06b51ab963a13d48908b06a3531ca429c48c9908223228d3d1990b0946963f3883ea34713c458e51a183be0d1a8cfc32b201544ee0ca871d227546763288676a337160c8ccc899118d465e32a827e8fb304243ec8676a32b10bc7544b25964a26b28c9c58123231d248bcc8bb11252c965928b06a257032c0ea4b25964a45e43cf821106560df441f88992255463e42687f2a28b20343fa513382ce0622895d15521ff13d458e50f780b6017410150f58f7e1fca813d027231143be0f388a68fb31f6446450e38cb611ca86dc03d019e435e00c8080a1a316fc8b750cd9152165a863c65b0cfd431606f8108a177010411750b78ab61602851c8c30ce9057e008801b02bd0aa61bb82a8a0cb0e0483250978446433284ac20d2145424e1c090baa10f454489550838056431a83ac7a321b541c63cd90d6a09700c482550578b7241c27d9c5b920e926f61b6909291e3425c84a48ef8aee4512476c4351f6523ae21d90f691cb1c9c84348e386e643fa46ed1331379236610f90ee91a70e0487a48cd84ee4342462c381216d226e01c90e2911f1814862488b806e415a088c03d0221210e01c908284fb0dcc13e426184420982131c22104c5097e110825e87770e0c1dd43bf87060efa17bc37105ed09fe1b9827e88170e1420542f386e20bca116c21f04590a76111829c86fb0db41be437b86da0dea1ccc38107310e561c08394873b0e041ce4481870e12021dec383077911fe1c3847e890b0e1c24247ef90861fba420c84310811f6642187d883cf226c0f347eb91361faa436c89b10d920d644d888a8faf226c3eb47e791361f9a007c835001d200641a88008fa320d43e847c7906a1f1a410c83510411efe44787be8f9f223c3e74875911e21d2461c8c511852056462881490232314408487991b221e243fc8d910fd216646c885891772394471488991ca2222431c8e510c520be472882e901f239440748a591da22923e1c8ed0f85221e476888690f723b443d486791da219a416c8ed105920964768824915322ec466488d91762232442c8bb11091f2e46987ca913f237444f47b591ba1ed2437c8dd10dd1dde4788776914f23bc3bb48a591d61dda2cbc8a50b2d228e4518596914322842cb489f913e165a3fac8a90b2d1fce453859683cf1fcc0f347ef8fea079a3e1c7ef03cd003e3e1800e8f7f1efc00747bb8f76003a3dac7b5001d463622f8424a3170134428434586de0d121a3c36f068d10261c28408881b0e142064483870e120a456c389115945762bb915ca2ab08648aa43ad87120eb20b0c57702c1416e1c4905a875f0e241d7511b871e446a857c5e3215d462610b90d4a30f1eac80550a7871a429a854c38d215142f634c90bca1330e3484c505f8702417a837c5bd20dd422e1b7908aa13f0e3484f505d80924172826c3892099407e2b3901ea063012c81844758af611d2806c38d20190eae1c483aa8a6715dc29943a787120e9a213c38d084d10861c68420883f0e3420f446f8af611ba236c57b08d911ce2bd8472891b0e3c246435986ea0d6224ac38f0929123e1c7848e87a70e2c1e944e18af2138226fc57909bd13762bc84dc86130ddc18443d587160f521e8c38b07a10f361c583cc879f0e2c1e74423871a108a212c38d0849124e1c7849289b315e426c44db8af2136a29dc5770a7514de2bb85368a6b15dc29a45398aee14e280ac38d2029456e1c5915aa30b1724846510f871e443a869c5cd21a541562bc9054a0c70ddc8315183809a21728c0c44d0c9545fe0e8815aa2fb06248bdc8950fcb23643f251798aa62c72859c5e321651fc63f881e6a2ef154c890517580720e6a8b9d0e10735200e46c88029103226c440482791b2209a8b8c063040545be354916d873645ae42688cea2d3047c59851678506459604e826aa2c71f7c46751618bc21c42456c5c71159457e31a863b0b5945760d38160a2b701ac2f183d481e703cc077802487370e041cd5159802e)) (q (ReplayFast.packedGroup 6 0x1ffc44543bb8986136426d878b03f60eec21189d71c9606046a443bb90ea215c2308475077a0eec21280090b1e1454242534f88760e62944c6e725114d361e683d500c210029a5c03b045940ae04785fd086a40ac2055345a68a08b29a4c01f01ad4d1e28f911aa56b0dd416f92b4a68b20643fb534385be1b0290ec20b24394d06092868709054bf697e88a6a67f1714362533d8c16192a420c84111b522d645488b4a6770a7441087f4a673147c21053378b364cd62d386bca667005400f80d2a66317fc318532f8032034a996c015003e0342995c39d20c218c2994c59d0b4e192a993c4a50d514c962ff8fb2987f145c2064bf3a55e2fcc61f824f19694c8e1ff902ea61322dc3e7930a987f4c2461f5321802240ba98ec68d220d4c261bb837926124c7298fc5a10c954c761bb837904820044119531b8b321684323531987f6143a98bc60b213d4c562e287610d794c4e45486a8a2d312f48b453118b4e1afa987c01100360572986c7630d894c2e04680b8a613166412153078bfe227a982c01107554c0e1bb88dca603005442852ff8022214297dc5b3057a4bea97ec0e503cd4bee34292e8a5f321d43ff52f786ee0de497ac5e300d60922979c5c710a14bc60308084a5df1324976c06107a54bae049860508194ba637984b50d514b9e2e5905a8fcf1f9c0c452e588a22142971c68d0d794b8609b869905614b7e3058642a5bb010c1d552db8092214296cd2cd01714b5e22883aaa5ab2df418e8b2ea5a7173411951f386ea0de48f950eb8d0a047c969829b103e20643ef88cb21d60532969c3190636458e0a691630d514b4634782aaa1d3172487452cf811a02f2966c7cb0ff54b2e1ba8364a593026413352c78362287a962c5c7089a0e9a961c3e30bb2015c1df52c18b960eb295fc687024a120295ec12d02b94aee2e592b987ea0eb257acaf5134a0c5457e52b78d0a1aa295ac76306c94ace1bb8334a56301042e68236a55f0ddc1bc92ad80be0902955c36f0e3e2292412c825106d4aa610a8a6a8917168c1e8848b09c11a4e34b8692a54f1c7c3a452a59c563dd41628e968f8b1f141cb52a38d9e059c10981890fc621ec950c4c707620fea926c1a90e6a14da906c79d249901d6109807524194a7e07380e900494a768db837ca537064c38f8344a5331e742a18582a52f15042028fcaa437085c90d5295842e1612949c6d502d60bda948d021004a0a841844e339a660604719528f89c613f428084e909b22762850d0a10b0149e618e81650da20bda7e8d27913f213c44ef4b9d9fa22e72946ca151592151450b4a158a86156c50a528b8bde46727e8c4ff1fa14a260ba84e0a3c7084c8f1497f8a8625fa943c71d23b14a16109818c973b4a145ce850113b14a1627484eb13bd3f4627e84e7140129de0b2816714ed3e466dd88ed1f2210ec7e85283826a04c410143ed8be20fb2940c5570ab21504529527f9332189c4ca4a0b8c56282a93ed27d0aae156c4bb527d93da15644bf527b89fe13d45cc527989fa13cc4eb52778f46084c28091e2a4eb1e7c38e854b23d949ce1ba819d0405489607a865b244949c60cf84150a7149be2a984f5224149b63d386290e3a150c3a4526b8cce03dc2395269a2d61a92933c19b238b03c48e2526585aa4302931c1c320854986026815ca4bf1b1c417c82f1071477e306826aa36b08648da50a38e46477a2afc55f0c4e1e6c10691f92146476245ec8a5117949768fc9025020d05ee10b81090fa61f543e1889702f6161292dc03d019d49662e286bea4af185413652558e3a1d223f5c7eb0369493e2a98213249d494e2e48644a4a305d426f51a18aa64682927c4f5249b16043a3d1790e8d079612d81e4a3b31e748ec524b871e0e3429a524983c204228f4c417034e14e2435d1e910d5491e0d18202968f1c7c38e8b4691d323a40db47eb8fd620ca8d0c6292341428e44b877321452c8e38e909d16461d22922c045019d490e3e8884ea4831ee4423523f89ea455291ed04302b948ee01f90f7004948e687b8080a46f45e42c0523580860ea2919c7e510760df28e3c729238d48c63f481b6a45f18fc33f522da03a0ffa915c03f02b948a62e68230a44f21fc44a5225878a11ca911c141036548864448892a43f20d428e521d8d8e06dc3f5883ea437037c0835219a3b60e6a90bc0c7214906660cc819b0049485628d849b0e85484e346910aa4230c0c101503da07a1192907c88910d122f645e86748fb317c403b87d8a41b16148bd818ea41718cc904c7d11171481e36f8794a40b101432a84648d271a4c3ca52038caa09f2900c7b90ff147fe41f88990b0947f601a80bca3f7037408351f98ab647de3ce8582a3eb064c38f8346a3e7183413451f1815210fa8f7c79f23db1b1c3a491eb917620e28f4c87f098d424610c9090a3cf469c33a51e5842e01d427f91e38b0a45ec0c651e180920ea28edc801109d46ee8128584a36307fc3e94b258e46101428e4b1186fa46940c64b0b8e6a14ea583c20d015a46248d8889703be1f540834ad38daa05ac2634a6b8d8e46dc0834a218c4e1e6c2af81950e3a10143a48b230a39255e3f487f091d31fb447446798cf22c943d78b0b162218fc510835f0ad22c1c5358219236a20fc3eb8ad312ae46ec57dc0a904ee09c422d8ded1e312b4e5358afb051a) (ReplayFast.packedGroup 6 0x16d43bf878d18321c3c25886f3180a0acc607935522dd303e2bc85770d021a0c607935b825a1252602c67926b6301c9af8c030576404460252fb9826304460a91ed0b6a1dfc3c68c01007212cc1cd884b11524d9c60c870f0de64d6c60392fb0cf20b149af8c02a5f74bec1648c04a6cf300460a8c13182212cc3bf878d26ce1c5c16f803923da16d41cd884f0fc24db29b8c5f50cd619129b6d36d0ec64d7c601836b035a053c15c8c0526df0be419a536798024d9c9ad8c0705be19e4873935f0d1e300c15c8c04a6cf300401c91ed0b6a3044259839b109e1f8437b8c0705be3044600936d26de439c3478c0505724d9a9b7c5010299304e6098c14a6db15e42bb811b0242047c6078c050d3212529b4c5790aee4da29b5c68d221d4da6096848ea6cf474c6015361871e42f2609d1ed0b6a15dc9aa935b180e4d7c6019361066a0cfc17c86eb0e16301460c82bb0d0a45bc25b84bd182630049b2c76726c707442b7536185660b7416f82c91802306460284bd023e1a141cd916f108a1bac40c833d05e20a6a9afc5c926bb0b6c118535b849a09446018be126b3010488153578dd6444a605d15b18154d5601d8039180630049a9c5c926a30b9c860532b8aee15ec97cc60b083d4ba62bb87670ad547b62bc857b07ae0fa41ed8be11816473e03083cea3972abc2a18aa88e971e743a550f5949e41662a18a48a0a31e7c38e91ec9fff17f42dd932a92ff01ac8e746f98aa61a7c83a91370df125ee4bf897a9fa71ec438b47198f5e1c627e2d283220d3e1e0f491ca9e5716cc9744c3f811e10cc61f4e4b84ee222a68ec2711a39206e14e881b1d7537c643a881e9af71ec46adc70f1a871e2c33f4cf588ee14f467a4d058e5214ca67ac5330a2e10cc5d74cef8a2e2eba674c60d0c95339e1ae826c99b70a048ef4ccf8cd6191a46cc5a3048d21de3058422890b14044f143bd8d4a0ed631385f4874b09ac1d1c5a10489003e0248043009e013400a80110b96171c1d283a3001e0ed42548d53002200541da84a91daa004400a83b50952093c2ce859920123bbc6f88485077921ce047843501710ef6008824504f60a044668f2a876b16742cc83b51cde39c47038d75077a091413d8281119a38423fac51301561ec43ca43b58b321fd467b8ce519f2333c1da824504f60a044668ce690af15ac0cf8574901b15ac2ba8621833e14ea055c5130db6142a007c027002a004c00780ab0c421fd61278dfe8fbb0aec70e4623811e17f442b46218b3a166c2d78cf719ca33e466782770d060ed483787f70ffe1ff481c886f0f9e22a435586a90e721d0437a8cf519d6188467493410a2a10942b98cef035a023c21a80bc8c430b24157834106923aec67343b58b3a0acc15d82c119d20eec67540ab8b3a166c2d78599004e005400980110242350c34180ab0c42343c66883b510ee21bc3f0880d1196188c15982bd19fa0abc1a083491d7633ea311cd0f0d0641643559057035a1ce42ba8d0a876b0e1c2408483098214541e984251a0634142ec808f0bfa10d45c2892b076a43d2310c68302420e1c10f82c50c42338c31184810906130428a83d3084a336466d85d90bfa145c2cb8cdf11521f7435590590e7206b42b94623858a087c43b887310de2004465888b0d561aa42f486230b2d18866a882c50d06048446c906f0fee1ffc3fe886f0fbe22a424190590d564ba482b8515035a1ce42b98d5a815716bc2cc87f51f0e093c34181210b3616bc2cc83871d12088c15e86210fbe21d482c8e4b07c6015c5c280ab0f7d188646786830d521bac76986ab25d204841c38d7b10e63a2411185e90be6165c3108b849f0f093c1288ec505f23a5a762c599048d3aee2ff82751b81392e24084c107a63ae26bdc4810906130428a83d3084a143c7728ec51d7610d41f18b848feb1fd412782511afe359e17c82469a930b2415647f58fea0af41628d7c8feb1a0c0908387049e35f46c88247048a088c1788281053635ec40c88210bfe232c3fa85e90d51350e6a9824f1da9215e21a840a87770be4156400f8b3a166c2cc8027002a004c0088e530776003c7f64485802a0ae415f88571ea20be47c3400f824216bc0138683001e40147718de71aba087c13b82c51a92222c24187ff0ffa14543ef88a920b21aac82b81ad0e7215cc7ff400f8242166c2d78599004e350c7768d651bde087c162800f10ee1f84400814d20b2222c0598484801f1a0c0908027002600442408483098214541e984251f863f4c02b808f001d350e2d78d431bb13526162821f10ee21bc3f088011196053444586ab0c5a121603c8b84801f0b1410f868302420e1c3da800f119621dc2424d4391b23b42492c7e1029923663418121043e09dc162888b0fee1ff443788a9090b120435484c10dd6143a1dec2bb05820ef471182f91c610ef615982bb055a388a1ddc4e308ee0eec1e984c120aa23641de8d65090a402246ccdf119c212160c08484877b048446c81811ace0ef468648d982421214777885720a241ba42bc2b305720ab47a8448582421a0c24088770fc2053415982bd058a0ab474743bb8776372c75e8fc31f8a350c13b818111b10eee09084c307760f846b28d671a1a33841dec683043e09dc24092f911150eee26184e308ee24945c28b9313ae06046b28d671a1a338421a82770776))) (q (q (ReplayFast.packedGroup 6 0x32b2376ccb70efe15e43c6842f0dda0e64387882387ae142a3f3d38119451cfe2ec915b18711bb6217873f073232a4376473f885e0f941cc46f184321eac1be908f22a91bb66468ca7198e32f425293808d43490c1cc46018aee1d942b54123824630922b0c5790af617648ad8c22880f2f342a28a4c82474da465784071966048c23fc4a1197510262bc850a8247101c65981231946145c204847f01521e1c10081f10aee33d422d85c713ea4ae408c896900e62fd223fd3690efe1e342bb870f08fe32bc28b8497179911fe2bb8cc7197a128493244099966101c651936926ae15e42bb8409198e330c24b9398881332dc3798cbd09424e920abc1570dea1bcc63e4157998e1bdc64141239966101c0548cb70f0e1dfc9b48c89070216d401a84390246055c6528cad093e1a0c1ce884502d2227c10f82231876318c64e876908ba32ac3a0892c82d315e42bd85d922b632520abccb70b6a055c21c8035093e30fc42d839c82af4da46574123a6d232bc0918ca2825b15e42bd8c188247101c65d8595196604b4644849f087200d465b85b5073a21144378517090611fc0b4811b2076023c204939d0c0a212c454884f0fa217dc27180a902461584300824f17d22f9c0ab8349002609b2300c6f50dd6138c2bc851108ae15dc95189e68ac3023c27180a90aee01b401f81570dea115c93b89e682af1a94354873f0566055c0d680b7058f037c10b91bb0211048e2ca8cb3025a322424f8439006a32dc2da839d108a21bc28b8483024611fc0b4811b2076023c204939d0bfa212c44688a9109e1f4427180a9058e00fc2b086a50d521cfc1598157035a02dc06f82170b0a22443e18bdb26a62f7a2b0c6f50ac23102163ccb31912127c21c8035196e16d41ce884510de4e7428b85fd0aee0b1c30083e9172918065f48bfd193a2f92163c407196604b4644849f0b2a10e401a8cb70b6a0e74422886f0a2e11fc2418169011e4e74425888d1152213c3e884e30efe1e342bb83d70c0245bc352873f0d421c4418589f5058e084c3f388228d4315dc502855b064a478c03980b68c03138c65b86f10dea1bb42ca85170906046c9ce80a90ac22f6c30045618aee317487e81ad0ac24d4c350845d161d317616a82e118b9180e2bc857b0bb2456c64246018c02180c45388810a2e11fc2418169254104b66598407196e1dfc3c6870f025a321c6498c8d0de612b4650851723db4da46454ca18aee2f32096c78d080e1dfc3878cb3196e328409686f3196104b601a85b526e247b442387b926c204b2664c5790af6456c64d4ca1996e32842ec935a994332dc66380350b6a4dc48f68cad108e1ee43c6877f0e1e04b437b8c83274633242d1859d19420ec48618c4b07ee4eac1278bfea75700fc9d4c05f010932862bc857b269a32829d1ccc70af215dc66193998a2e13a45e15371896e12ac6635361806a16d42bb858f0bb24d6c25b91ed179a212c2a19360a6b715e42bd915b194104b60968cad198e12ac9b485771986499628b8bcc999315e42bb935a825b00d42da8577096e47b442588a9025a2f342a185450d4a1ab45ea8a4d0d021a1434182b306be319c09582ae825b12dc2da85790aee0e3c85e812d092a1a042d3859d0d4a1aa439c87410566430493282bb18d6332463452658b6a31246228cc987ca4dc2654c57907ae144264ec5c924c924ae2bc857b0bb2456c64e4407815230949d18ca92752323c22b842f006a32dc2da936b197e023c1c285790aee15ec6648bad175e2eac495839d08f611f420388450f6a227c02983b927313326217936b197e33242bc8577155211e45534cc9a1a6311c13b82711992315c2e293aea75332a49b5878727524eac9d68caea75f1d8c67453ad893e33d29d5c43326d61e1c2bb8c8b0a2e33d42a98bb70ec6324455490d304ee30da9d4c0a908ad4e9e3068644a72f466433a4ca9a6d602a46528ca9190e10e424f93971956115c2bb8baf0a861d8c5da5397a6d632946548c87093e10e4054861b272e117455253a3a746328c659936b195e4e9424b8cb0a74b145c2bb8579178615ec65884c322b6325a9d1d0d3257632dc9d0cc41049e2fd29cfc5b7006608b29cec51726814e6e3dc85f4a733174c8648c9c85b31a3c09582d9055d4e5e13b90d318754d2e2e1934aa72b4b3c92188d2a72714042bc84eb178d0b8e1718230913b1fbc44e857ea7231a1c24052e58092171c972538f8af20fd4285538da26e1bf29c5c167042613ac3ce917d0b014e260e9856ca70f15e42bd93868f7b1ef4425531f8b324c7a9c3c06107e20f3a9c2c44d2707171c8c55381885e0e729bfc39d23b64d2a992c27526492496492884ea6fb15dc5278545179d4dee2bb857b26f3029430b8426a6ef11049b353758eca15ba9b9c7390add4db600c80cea6c71ce49b153678aee15ec210841f0026166c428476f8ede160a071c0e101c61ed29b0c8a90d494d5646b86fca5f715e42bb9360a40715e42bb857b079a0f3c2d08019084d47b621c839ca39f0b7c3b44a6b842e037c535497b92f615142ad8a06a35f264c2a18998a12b03949014c1987e6473a60ac20d1822160a609c1952129303e607837c9823466433b4c0fa35e20f2602c39118264bec6028c150af215ec8698c03049e2f8402f915b007e0fdc0424c05a5f6304c6088c1523da) (ReplayFast.packedGroup 6 0x1bd45ea47778246300402385e5185e32dc3bf878d0aee307c38886f517b1179616d822e85db048c60082d9808e4b4a16ac12326a6461460041238aee15ec09182d905aa182c21380130bca0bb2336c01f002605622f2d35318810bb68818c1a85ab309416c8c4118c6322465b81231972318c17682d50f964da49bd85e50cda1264629466da6f6434c3368c5a8c3b18742fa466d8b6200d41f2804b0de631748b745e5996e32e42d880350876048c63182ed0f960f941cc88491166213c3e8884520720e0416a84e30a7a1dfc3c685770442023413a85ff21a6179475d80b920ca4b3c318889f0e1e0dbc1a08b4703260824336866f0bae06d43f6877685ab1f2c9b485b126f61a04423803508760f941cc8845207232bc341868721a631bc62d812b05aa3aec1a082ae8f974da49bd87cb108e216c4028c5290b74dec34190d3100a316a423d36919161a0c6428c928f9732249bd880518aa4d5c3e54805887600d42d8885b0bfe09d4046843b006a211a3e5c5b111464da462983810aee1294475884b11524d8c35242ed98c632dc2d8937b05da1f2c62b8c4f07024da4629849f11d6212c454892d0d062012496d37b1147434c62d48058e821a923fdd24107311f2e6318cb726d21fec4968cb718c64da43fd88a30b6228543e5868121a6330c24f8687100a31bc1a0812b05aa0aba451ccb70bb2434c9ad47cb887600d41c085ff04ea0884451889f20e61f2c42292cf0aba23aa50ad0d319951fee2ff82210b621fec1c08c23125632fc2528683231e23aa3fdc5ff04ea08842d88c8b0c06285464742ed98c632dc2d8937b0ff64da486982ed189e322c3018c8f1926088413a85ff142b0e1c21e87410d0641ca176c6eb26f632a41768c5b0dea40c462642ed887600d413a8c3905da17fc13a843b006a16c48328399109e1f442ad92ce85db1bac6658ca905da285261cc275087600d49b486eb184632fc65486830bc91fee9bd8cb70ff61bcc62a8c8d198a308e1c084b7264a418447547fba6f632dc3fd8c55191a331c13a803508760bb450a83d707b6480c64d4a158bfe1bac2d890650bca1ce434090f08ff732dc37b87fb199631fc2e690c28ff732dc9bd90d30ff517962ff82210b620e041cc88451092227c45985e50c611fee21e85b11926316c01a83e5073209d42ff884f20ca1f4496781ad14290b8615982e10d521bd464042d9824632dc61c8c510ff630b45ed82d926d233025edc5790af617645ed42d985b22ff61278bfc85b315dc2bd821f0b6e4dec62c8c6b05b217dc20f8427003e004c2148033226203ec611930a98d702349bd8c59006615dc2bd87c90fee4e7c12782b317fa00fc89880fb261602d421481ad206a108216cc3872072227c6e086870d060d0463582d919991fee6128c51024630e43fd8c749907213c3e8930a98eb15dc2bd841f0b364dec62c8cb70f221dfc33f8c75087a10ec6599377191131d601985b7190631d442d4c83a31632223fdcc510bfe0234091937b187231640198cb70b6e1dfc3c684290ff606b496787c90fa21f3c81c884f11721ffc12f86310c6641bc127827b0e7209342f882b3073232245fa8c7700be4eac122833f07ea0e7c2d186c50e1d1fee0918c390ff6314263ac5ff011a00cc422884f20721f4412f930b04f603ec14947fb885217fc046937b18b200cc65b85b719061fec63a4c83885217fc9bd8c590b6e320c3198a151965320e45888b92072200475d906f06820acc1b14a158aee2852628cc51024531d683782b302b531469bd8c5098b309dc1388c589873048c9bd8c3904e2314261cc1232656110c2148033196e16dc61c884f10b6322261cc577024615ec305842701164cac2148033196e1f4440080bd01724e7c0d680fb05660a5431f836a98471f3c3ff939f056605725efc24d18e1211e2bb8c828ddb4e6c42341239846048c6128bdf0dda32e464a8c75086a17f40478385187232dc2d893690ff632ac837824d056633d48608cbb2066327c63c5033843e1a0c81950c1886a17f42d885e70c6222dc3e7887301f63292819c5b10aee4d8c8394cf5849e087c2d893690af215dc2bd8bf717fe1a0c8ad8bef03a217642b7873920e532ae64a8c409847048c6428c248ff715dc3ff87fb0f9e308a652c03f222a057263acc75187532861f488c498eb31d464fc1d1193b0b740ad4c75996e093463a4c95987e3092641c84f10921f44611c8b3017a18cc0d6937297b7456c64f49e786122372376cbdf024630946119369196e30e40e88c850dda3554624827117b6056a376ccc1199a1a0c65b8c9113ce30fc624827118b21bb4252884b1152320c5edc2dd17b5320e6668c8317ce0d8c39c83490d560aec6354c8583a215dc9ba4c83990232dc3bf878d199a1c4437a82c10cf1308e13b8c2518463104631c2e70b9e430262ec2b3045d308e6128123196e30e42d88277184630fe025903298474da465b8577186e310c0e8856f0e721d9462586ed184612943419268987300cc6208d55006600d40139033186d2f7e6128bdf0245308e37586f32226311260cc1d10ece2f9e16e836a97bf15dc9b24bdb83fa1e34126824f189a2fac168805f05020c2412049e78b6e16d42d98c37125b434c649488d8c1a09b242dc3990fcf0fa41ed83e5192e2fd40968cb08ddb1f9c3768ca5094a)) (q (ReplayFast.packedGroup 6 0x15dc887848f0b3a00548174237843e222c867888e846b15849b58237046a12cc2538cbd168e093463c42358ac24dac11b8235191612746468b4717bd158611b85b7043e08d42c8838301c615e42bb857b0ac2324c16284a919160e3c85e848f221e317c08d801f0036168c34085a7084e321c1278bed22220bc4122829b103a165c1408605189d158611b80370b6e087c11a813b0b220e0c07185790aee15ec25e84b907b64494665838f217a123c8878c6f0236007c00d85a30d02169c15c8427195a158414d82f1048d158640f881d109a165c1cc85fd08524ba46664237846a180c37b8237186e12f46254237827615e42bb873f0ac212f42599125198e123c11b910e8ac315e42bb8c93191612d4247910f191a08de00a801b0b4616742b082368e7f07f42bc878d0aee1cfc645838f217a123c88783090036236239fc4bd0966302c66346f78c064dac62185cd0d5205e463c825117ed1aa62e682e28c0708d42c884a70952127461b8c93191a161c1d8857907f6142a11ac2350b3a443c2e58caf095232ea11ac235257232c425a849d195e4dac65d4235846a4e822f5c24f188117a65a38c78846b08d42ebc2e921e508d6027902f0b220ec41ff82351815164e2bc88228b23308c64b458785d24ac216bc7630c8905f60e6924482f30104119412d89521aa2095c03d0226020a071c5d901c60acc09585d9025a2fbc07182b30ba605f439f91b3256216749ad82c3057a2f8c166817882fb0ae415f817905ae2f8a096c0e30566161c2e9806d025a138c0be83eb049e17a439f8c9521e600ac0c086030736213c3e3859121920ff44eb4591992a00ac3bf878d0022014c11b807b0b9a03ec387896a8b1f172c99142cd85f20ab400d8d66825b038c15985d90b1e4d6c0968123192a228c166873f008a0aec51d8178825b17642c7935b025a038c15985d3058a0af439f81791ace004411741798af215ec0bc458f8bb233245a3812d8bb209445f1412b8246228c50a82cc81c717640958cc901c6180c2c7812d17dd163e1fa858d80864ea2096c12d049e1cfa2b0c24709070ccc286423585b643ca096cc3901c7176409680e3097a129c11a935a81c7038c2ec812b1992120c9ad870b22263322241c12d0072120a284c0390736211440c811f053649e459844838b0e163c241412d8bb204ac66480e30b0e163c64a88a30e7e4da45a3803b025a4d6c25284838bd617a48b7412b89061764095935b0de6138c3c6877f0e1e05f44fc44838f1a138c3bf812b0e1e05f49c942d780be359a095c5d9025608d69b5812c825705f42bc82d7025613ac58c412b85ae04ac2e5817d0906142411a873e8a1317641278bee8907038c2ec858f0ba64e1c888805f1ace0bc48798c610e7e049414d881f0fbe120c09188a3059a460c89880cb02b5120e01b814c85af0b7c07141698f221dfc33f412b8c060f940be80e30bb2161c2c7858d0aee0b5c495848302463254451812b059a1cfc1728bdb00762c6c0b484370bce150c42488b30c5d120e2c3858f09050b5e16b8483824200e4598839b108a21bc275848085af048c45182cd05ca073c0ad417d8bb205f49ad936b05ae04b424c860282fb176424d84b502fa04b216bc5d926d604b424e8497024624ac97382cc81c717645f180e3192a304a0bed369114505e68ad8c6081c7038c2ec8cc917c6060c3c6877f0e2e1bdc2bc8a0109ca27e2071c5d917c6038c615412d8af215ec8ad8c9881c730b497d85d917c6161c2c7877f0af21e340968c99183e15846268c5101c64d6c38886f50a220f5c1fa916f0c05038e61685d9183e15845f185090c064bec2ec812d19323144626812117ba138c2eb85870b1e16442c9840907ae0e6c5988845109e05f40bc886f0fc2120c240814f098e065444187ef01c6315c16b8c1298af15ec58a4c538b9a0b5c8d9450987ea1dfc3c692bb0e221422628c5d9094e12a430192bb26b5313662680370e7d313664a8039187335543014c2d83fa1e3418485d3222217645f18c2b84a22fba611c5790af6456a5f7c5790af6456c5f74c1f8bb22f8c09d82d51827093439f41698b0e15dc2bd8399085210b4854816898171dfc2bc878d180b1c442864be38af215ec8ad8c72825704ac4518123196e17641668be30f0e07e41ac82dd039a0d8a166c5790af6302a095c8a3059a04ac0918c13180a49846044c13859a41fa39fc5790af61cfa600c09904d52f8e306904497b317149864ba1839a2f9a5a3c70b222528ee095907c942b07340ad492d893e10ac67748a3992a048c65b8c011836093c5f1885b80be00f484047e78b8e012496b466f8aee15ec22290a885c3011c2f242d5900a0b542bb81cf05c2114c2b642e185aa20140e785770ada32dc16a880510b64da4023842911461f9c869866f198233342528683072a212c45482e1045d19be65b880505aa40c445187e70f221dfc33f81cf0f1a1c44889877f0f1a1c4440282d5089e011c29e8123196e15e42bd81570cde0fdc8a5934c8cdf15dc5d28a3b174219bc60948a3889e322242dc5b10b6a16cc6488ccd089e1802423c3df07b63232402c12318191fb610b90268f9708842d8930685ab30fc16a477785ce43b2176d23303110b5661582d5185a0bb461787410f0e1dfc3b481231802011c65b878d0eee14fc2f28c1f0e22) (q (ReplayFast.packedGroup 6 0x430603382469623084458850bd889e0ea284bc2bd1be9420622780d6a0ff3b046fe82bd1d0d361604b8d849d933acc6c8842f1d9141f61098c84a0e70b6c85d5065976218a45da40bb8f4602ea81ac62916bd40ce314862b1719409e2b187689f8b156c3784bd19f8a282427a8bd0a03f274427a8b709fff06a41ac4fd180d6091267ac06719e920963d2821110493f1628084f313ed3f0603484d107a53e361a582ae9d7713fc2808ba498e731cc7e84ea7802600640424e718da205948774e4b8e161742724c7a3042614042c24e2380224db270dc4e9132137067768ebf07b63aca562c99709d62b126c2c1bd019d34d627f91e299eb0bf41234cab843232aa677c097037a035a666ca9f065e2a0a412d279104a0df2665c34f04d932fe1088cbe999304fc662d17d0b0933063138a92997f14046554cbd83a60352656c3e307d23e32655c7ab195347fc8c340bf803e033a05dc4fd271a1612001c0bf000602ea145c28b0cd1329e6538ea7086a3602653c43b085a3612650c09901a5326e03083d0817b1a1408f829c8017053c00580bc9933047c0b44c8f803209aa2a5c79f0a9532369b58fc499170b0c87542a98b560aa261ac4ff1869180629f86008df31e6437c4c87885a3ffa642c543250d01d627f807499031e749274c7fa55e445a5f1c2bd212d2f865f18be0968f08345a348d58b8623522b0c5450ac131e6089925a85af171416b4c77806a4e0238cc3750e3131d610f8e4a98e7140493d4c7181ca4812592c197164915262a4913a8a33152428c4c5b8b86316a628c27518a131ae2b2927098c708348fc4c618ac6471a475c38111d5223e110888e9117087c44542d582760b5262fc0ed21c531762bb901e98b700ec1cc4c5986ca315e1b5819d06b131562da8ca098a7012422291ac98a302342ff825e989f147c2124c4d8a7e48fa623c6e724a11be627986f89873067c29b4c3580f20c649424c338f161e1434d913898571cb46154c2d83e607ac0ea4c2b833e121c2b285368917006c0b7848a9847183c2134c1f8bb60f42609c0650405301e10d80e904052ff65fe8c0717c60f8c7cd4c0797c234da5fecbfd17c234d25fecbe31f152fee199824297ef0f6c75c4bef9f820f6c7f64bed9a3233746a888cd1a0d1f763ee82b9058a3d1a3eec7dd1cad2fae5f582bb057239225f5ce1b058a3cda5f4cbe91ea20b147114be985760ae47384be387d20f747de4be19a9e0f6c6a04bdf8d260aba5eec21103112f6e1c585e301b12d1e2a2858091f723ec2d64a1d943a2d1c580813f13912d1e0a28141134528764b98a1d028628aa523c65f0b5926f63d589bc947718a43cd86749257028c293842491ab00ec9bf4885813209b2423c77d0f0a1da2402c7ad0e1d19be2bb92468a97152c38e925524ea239c0eb921e8c07086c06590be85c7127425a84b305c6324a2b0c1950ac11806272913d244215fa2b0c20d036d1416247859d26010ebe2e783ae846b0fd42b041698d0a0a6a0a4c2c5057a30ca091c14919624dac65786030e7e16440a481230a0a130c300877f0af21e3445182350cde11340b48bc50f4e17bc5e38717061626f45b5466f8a0a32ca300c601196514162c886030cde125c261853d0af207c40fc8505148e075439fc13b100914162a285048cdf4dac657460382464dac46a859125ce19bc6598603195e145c6514603995e14162bc85770986125c5e14123824605242c883b107ee228c9d58c952741048e09181490b22211c1d8873f168e0fdc30192fb046a16d401c839b109622142c883b112561414657492ba5f61e3494746038b22052439f8603024608d442385b512562cc41598bdb256228ea5edc2b918c924ae08d892b12d528ee2c88149168e048c11a88470b6a00e41cd884510de30cc08f936b14752d1e39f8603046a048c2da81490b22211c5a38c69023e2cc415982b9256231125a3c73f0c06017c09182350292164442385b500720e6c42290390aee15ec97d868f18a632f46228121043e2cc415982bf18fa0be46b38241055a0aac2d0827b003e0d24213822718aa223c6534a3b8572310c261939092d7048408f8c66925715e42bb868d09291cfe39f88d5829232c239fc2350292164442383b107ee15e446a4603846a05242c88847076215e41fe86030e7e23562758b928e7f05245fc817f18fa052412786a91889180e0a4859107620ff411a884713ad048e09182e3a6d6322a091c1230b22052464684c3046a211c2bc8b930b220ec41fb4123824632544958c088293052430185cd0bae161c5f6825105c631c2301c1490e7e180c11a88d512d64aec620813b03e207e41278be117d61c2c16f901121ca2fa40ea8bfb05724b1a4b5c73f104631c246ac14911aa24ae61b824f10b62fb246ad2bb2741220e5fe8c488c07048c5a38603180d1cfe1268251186e4aec5f245e9a1c2053a0a4c81d110609342f4873f0b220f6c2da8c03024600c411a81210736213c3f088d502920c940a748d58aee06b49ba88d491b3048434382b716620c6414d48d5980606c46234883968e31da40ec5cd05d208c22f4d36b103a17a243dc87b11a9208e38586f6903b09341288c430b0e2fda3e3c5c521ce1d8c2d386448e7f16441c883b10812216c1fd46f785be0cfa301c2d9186a093c42d8bea8b2f19ac14a45618af2) (ReplayFast.packedGroup 6 0x30c2b1844f0eca17448bd8bfd06ba144c3b286590cae4a8c48093f127f24f242d681ab054645c29f8c35d12020b2419e8c4727e230ca8bdc65b07164e8460f801b035645eaa01cc7311ba3db2a00c6bb2801455e68e828d0cb20d849bf8244a2471e4c3c287910f16455c89154018d6644e29ffcd4b049e3b329fec9bd151d48de5a4832b13a9249e7aa8d2b07d23dc2486c6b71009240648688f7124e243c8a489009e5319ec68ec2890521334e91b8d18936b334c1398cd0862f0c5c4da4d0f84e23ca2671cce31a3a343a9bbc61126ed2c761398b1ca7f700e425e90d092831a644a053f98eca0bba905c5ff04ea023490580b8a7ef344c1398cfea39f1e143be91ce98231e9c60853f58a8a2eba9e9c7a90c564f4c33a4b2b863a2caa8f3c7a723cd4f8e55685011315407e80f850127c54fce51f84f512ed1bee3d286fb06f94fc63c9879127df4a0c24751e78c56479a9f6d1b30bda3042666cccd13114fae72d84a51c794fa626f8b9c85e71b4417953e78f5219d28ccd18f233219ca9f2c3dd1b954f8e27989c8a7c31e9c8f353df84324f763d58585211e46d29edc77d0f164f6635b8710a7af2f1c27589f8a7ab1adc38953d3919246f29e8c50109e64e029e7c0c3019240829d9c2711dc14e460f581fb023148363c281a127920d6287fc211041625f2878c4e327213d9e2178f669f27176c8784f918c4215aa137c7930f22184413793b3013a080a6ddc1dd068923b634f84f30aa64832420cdbb1f2223b421e84391f251bee42086fa8abb157487f50b78f32140485b53cd8c4e4a9a80cd01923e94e469308b9ca54308642c25241a79200928b8c7930f224e448b882488367084c2bf81b32481040e081858292bf071c10e49518cbe0f049504941826e124a49cc9391282257c194893a92830c841918940927319e44a8832f12714eb66a593ad1ed94f2e1ed8beaa7931e4c3c8812f21dd4f1e3d4837ca76702849d953c58a263db29e1c5c707f54f0626483faa77f176c1ea53bd878214329ddce09057a3a429dcc0ed08dd4ede2a28b7a9c4b0aec71252d593760c5c4e74b3d967a4b529c8c06727213eee6a58fbb07c63f7a9dac219041a084c4b953b38c2209ba9d8c5450aaa2e529d7cd4b1f2e0fa47ef53ad82fe393a9d2cc4717394e8e00f82aea743176c1e65261a50e49829cecfc91f2e3f544968fdca7231e4c3c287910efa4e429cdc60f0845459604b80950405419e3c9879126ca4594833406580ca0f429ccc61104d54e4e0508202a7234434124538d859e0d629c0c4e913e54dfe008801901ad4dde1ae8268a2f7196c3c987910f1644e4326848b22f54dd627a857ea6e705042ae879d09ea43aa983d3070fc5406680c92a6a6e313d42aa9240a6db155c2a18b0ea0a715140ca9052a6cb184413441b3912607743f481b29f9f10147e7517d80ba05da8a1d17d03ba05048a153638aaa43aa9b0d34d07ed4d6e27a84f113114d5e3518c80a647121c34d530d8aa61bc2983c1950f85298e531840514cd4c061908678a5d315a431f8846a4f30c240b88244a1fb49e487e8996a5af181c32252c78c22300289bd1370df543ae1038581112a224c3f287e921d606228bdd29f04051fae94d81930fd5397e3038646948f198c52341878aaa05042bf917b030d390672f84991c814a8e3c9879120860562176c32105d913e60d4836889ef13dc54f899709f22af227bc4f70a0613ec54c44f7931213dc4c742ed84220bb2664c16504260c4466452a1a4f64a22176c13f05d94a3e0228158a50f0e3c1c584d8a4f70e3c34c85aca4f313cc87e898ea4eb06fc06b527185460c22745c2bd1d1545f627a8213028245f489a52659d7a0f7475852618c9a137a37fc68d0d851bee37f876d0df549563ce9254a4b7158c29c52558aae15f2557c5510aa62aba2b0c20d0ac144fe278820d0aaa44fa2b0c57f112602cc3f48560a3ff137c8ff84d8a41f3f7c7cb83db1f752c96592920f18e146ae05991aa986b059461a43b381ca05ac1d94cbf82ce2c42435c32f197d0ece1d986d510d53d8e7b88f6307b63d52928d251065e0c8c4c15251930e0ca452e524f84261be434f87711901491e2b391d0a48b0f8c6ec513fa27e15fa920d17d0afd48fe14f9062a46f3c5c1f48f06a46747747e883faa40748dc3a551418ab202bc6eb507f82d61312777d1410b052fa65f4907f24063bba3eec7dd1daa37fc15e8e88a43f376437a8ddca40b33746ec83e91b79480e15e82c51d1d34d60b28d34a3f31e742a9858090d721ac2334b3d865e0c5459e5077a3f23b420c6d077031947fe0b7849297df2fbc7cf51f997ee3aa28e5c16523c546ae10691aaa38f14e429981a3220d46ee36784c6a3671e9c2c2518f8f4e15f283fcbe91c0d2fae5f5907ea2df43343554ea587d20f8c75251559a0e3aa41f48ed0a29713f46554bc589d62f1289dd04302ed0d561aa8202a24b1b4418e86fca22f2afc2ab8aa4a1fb13d42808abca1e30f0433450ef8266080a69ac7a71a693efe6a88feb07c63efa7c6c43123953c462528f109acb35947db83dd1f85040e812810287c30f847de48e98a022b120ecc1331f19063e0ca88e924a9062e0c781d9031543ae0ee81b491ab0b1425e88d4a1cf3f440358667183d43961a48368a19f074c1b550c98662273a861c35b01ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1e520dbc209015a06daa0bc72b06b1465e38e85470e8531f6072919698f731f463d820291c719544715415865e4692654c7a9043232a2a09c6d90dae16b2942c32b250950463d8915f0dae1abc388529d842a4a72a07c6cf09de1bf294ed29d02114a1603991a5a50a46948c351bb82ce13bc8dd51ff8e521c943c18507100a1ad48ff83c701b1502e3d68768a8130f0493546778eea19daa02c7af0cb648bca0250979ad20af46be4e73a12e39caa02c0ed2816317ca048061280a196c82087af0cfe18d480a9101281b086c3b381d4a817044ca04d40501da196c8208c5f0af6086c08c8603281615ec32d8bf32811502e3c785df2816405484c820327f23172a05c7af0c1619faa02c65b0f5e501433f54098f5e23943ca87292131501e3578804a80b317c1c583c30c76036431a85ad0f5e196c10d863f01da410480a83c1244a15eca028c5d084a007c5f982030f2a1b840bb540598be0e2c1e1863b01b218d42d687af0cb615ec3488bf30f29500e1138278a8031ebc33f53f989aa01a41e953f18db6137a9cac43b27294e863058426879b0f349d093ed8bbe1e529edc45b08ae4f5e2e3902ea793173c8174ffd893e12dc7fe53978b3240ba363c2150d8d4e06351854708f23fe2722ce451ca54dde4268c5aa6eb3ec42518fa4a66b171499a8644a6e31a3424653658b321684322408380c2020a37dc32d0df54d2610480ad031d4cee02683a8a547184c20f4dbb8c12191217ac83b106e209c4168dbb05e905463c287790cfd052e3d093ec8247048c65b400582a200140a54c158f4e3052722ce3707b63912517c5550a7e28ba938c4bd1c59491e2f886728517184414551718b8645c2919c6e124e1122e36f848aa4331ca49234fd18bc63f42635c73118d5236625388d8a423088c99d51cf86f248428d6cc731ed946ae333865b0521386e1958a84966f2cdc70d8b5c966f0c4c1968b369c370c6c5944c11982246ca59acb3506360cb45934b35966a0c4c5a94ac586560cb44fc48e9958a23a470d5075a35641d45ae51ab865a0cc44e2519b9ee6463e6d5843b1ea945b613a8efca2bb09dc73a51458f461602891c62f20c20e52641cc830731439e6d58efd04e23a5a83ac32b13d5405e00a801b01093e2e80b93d70a024e020d9c1b31a3b347432e86ba9e33263c27f8a989b33366478c8ddb04e23b4a709c98f09d62ada6f7c4e509ea26426f4c4492359343e7768d0f1bdd0f7e6f48f8b07be3e6a6f4c3e507b23ef26e6cf97087237526c5c061183d35ae6ea8fc9085e3e5a666c3c1188d2cfe8439151096612647304add945615145b64a29895a12ac7cf48798b8e0eb240bc5db08d2326a35dc05f1ef51ace2158dcc88ef12a46df427d8b7e00e425e916d0d5908de1388236836706cc3598d1d08ee19ec32e865904fa1e2c48690e7165e311c1ae9279173a4d941678fbb1eda333425fcd8b1bd111de3c581b30d663474486833d04fa19ec16e82db0cba4ddc8e7830b0cb619643c987910c9e4e447c3835d21ce3dec6238c07173a3eec9da853d1452448456e8b4c84fb06cc68e865d0cb23f441ff41b384fa45741b08d1d0d6609f49c881b30cba2cba0d9d3b50f0a1e2c9ed867b09c6197432d86590efa193c1ae927124f24d9489182cf216648cc35d8391073e1da4286853d09c211dc40b81b3224221e419884bf16e121e64e889c5243e02cc4c344bf828212fc43c889526e9205e9da8a2884fb347432e8b2f0d6634747c3865d0cf64ddc1ae91cf0a7a0b6c18587930f224e44271865b0c9e0ccc7bd80e9180e0b7408c82051452448456e8a8916e22cfc56d8b610f46096c0728581102e09f256ed07513a22d045488add0282096c6fa8e1304ee35aa83ad0750f4622448a181ff138e266c072827e836744848a289d115222dc45ae8141016606ca8a2d14515122cfc56d825b1e3145162bf87a31126450c3f48987138a46ac4df4a29a24228c45148a2b1432039413f881720e93c666cc8f18978b1e9c9cb918e965f177412149ff965e27dc27289fe965f13d45e249cf965e0c644e74f258c0a45144474f038f4e466c33a48c991924f1a772d2890a190a2e2ee828a9b333b941398d989dcb361c13a8e789cf726f45414db59d4236d41388f0299f708340a09370936b33ec4da4d8b963a39ec13a8d8a99f709d413b8cfa9bd33c946f482711dc9476e2648138a37b23248de515da7b6144a840c4b70739338666c83db19c133466688d0a9e5346d4464c8c927cd396e24e84af1ff1356625a84ad0936396a68ac2711a2934468ae887699fb12dc24f8d5899a334446808cd119ca226c67e4e5f82ea143271ac5c71cbd38b69a585c300764862359c6b31a3a3ca47168049071219743c2877d1ef6500400c836121021da2716c65d0cb248ca714ce291c6a12947164b318242129c598517ba696476c62d51718b7616d477650b18b6e16f42e18fb69ef717741224cf98bba42c2679ccf3097a129c7bd4cf39ec212a47ab4ceda2e233b467984a519f145c68b884bd094e35628b8cd3f095234e28abc0152691240634186aa8df717bc37d46b38efa1e2c68e828d0cb21acc16782e905b649e4388851328051ace68e828d0cb21acc5fd93da8d673ca468e8785051a1df448087690d761acc8914901821a0454794915701963474146835d0192) (ReplayFast.packedGroup 6 0xe341c792190e5223fc299853d0ac6244405787ec88eb199c23a54b592161c74a59c731123952c648e924b11fd11d61c5838d01ee11d2a57c8f300e623d2a56cff7094e39aaa55cff11f561294801524b833e492a642c219190946c632d846ca12b486c8d89094926b140427594ab126a1b6c49954ab89c613ac9438932a9530a7c7d349018b7e2402a53c6dd22c249e2a52c50728693b263138f02994f329c76454a3866648faa50c5c50c8d527e00a8013038206aaa4ec7950a560ed23adc75b0ea21e52a4dc4fd0a022692a4cc4472081525e35c87148bbf177c37392eca92b1d4c98f50a18326156405990a0a9273e5c7f184bd1c9d3bbe10685451ddd524672b84a71fb5523e2a085590aa22922a46c55b041a4762a45c5df0db64bb2a44c5210e6d386632d8d8a8d4b386435254818b8a1c3aa35c6070c121e52a33c6a309ea519a710c68d0d89380e7348e0305763882a33c55324050d561818354a7271de434d53478f5a1c5a98bd4811c054c4628f856ea3171ae42e8517388e20efa8b8c59b26213b5e09b90549d5b3ab476b84a71c0542c634684929f131e2c3be8716883b03c420e4eb3a16245c475985b11d613d1e35786b50b593d06280899481df0de407780a304052f8e5f18f429e7b390c2568e3c9e73029422c4f358bbe1b6c1ea4d1fa8e237624a3c6db09b924de2259316919700e41cc48a181da039c21148718d0a0a7220ec41d20811f266c781b11c0d162601a808d01721f243e89039109e097c2c483988bd300e421c84b90bd20e620c6c4ef02ce06348dd400f8752003c1d3485981da512242ac4eb0b09214e10685450b051ff631585591e050fb68d9889510b20fb23fcd17300091ee63dc807700f224da3dcc94700e62622352d46b1d69187628f89408c2f0f04a2344819f124e4c6db43bfa8ce456a006c43b001a3cc21dec0a50c2e09aa1dad423092500361da800d1c3a10a499d400d89020ed421a843d08520f5c7a08e1d1e72462c8c185af0b3a173c7a38f43268e3a2479e800d1e7e0fd41278d20801b130c2ec83830de6126c34183bd001a00241df88550f6e214c45488ab11421874352448188520ed42408f431c3a3cd48c583f10b9e1fe46904481a67638721dec6830bb216e426186f3090221c443787b911960ef21dacf43076a10a41d787f9849e3a221dac429027610d421e8d1f291234841eb8429075e51e402183f11d123d0c79f8f3510ba16f42ec87dd1e8e41bc37987fd0ff222a43dc83b50d595226690947900863cfc42e84b51e8d34963468d238a3e124a68fc3a7246a0ea42cd8d251a3e004c0078c4f1a4546de8db8104a90f166c2d386c4a90b169c249541982465062903c579240d458e341812122c5520e1438244935b18ac9f343f981da26b41e0939107f211149dc410b967a2822082c10503b6042a33bc7a1107620f446b88c30cee1bf23f7c37102ca1fbaa40d481097612bc77354819dd612d4770521d8f3e06542a7921c8a3b160c910851ca79b1e6c9e6547f983605246254c8f848609042d08c8ea72709d4782409d84ce02749c94e2989fe1612679ccf31c5151cea398ddca8fb0c941988678a8f72504944547987ea48d2a3bc911004951d6a3a930113d551d6191832f134d0a6e092829aa32b465476154739f3e10ec7f754719f3610ec7f5546f8c161092594c9c516520c4457f513ba276080a7b3cdab1ece3d52921d243016d51b622b93a108bd51ae1128e191e660ae4721546988763b4a966c033045a4b3405a50c9865a43225beca0906562df27e4cfe11f9210d46ea454b880a152a321c5a90b3e190aa33d055203943be7e88c469f5b0ddc0b690ef1f4f1b74184404f809e173c1d54e419c82399c7d684a71fe5390672084b3093a3e9aa32c501250b059c94243b38caa0eca319c5ff0c6550c6110808d0f694f2602793c898ef0064a184901894a31dc8b58900a4071e749014e1fa8ca389c2528e1ea8cb12f42538f48a5bf171c96f54639fa203dc686513d8a8e44f243ec6db09b11db63b6876b08f2131428d888910f94c1e9838188a8c30de43328794a143083485041a3834e068aa2fc7630c955136289850d07825132806d00d272151761f79456a89b5134239543fa87e0fdaa2dc5c50cfd51661699062a8af172c1d354558cc60f2c239545383760562a1ec38d0b8a50f2a1fd43f10a1068e0d18024a8a3086c85f544f86c215b2a26c1fb09c1512e394853a9617032c22b473183522c2a396c72d0e6216b2a24c65b2081511e0768472a88b013481754438992147c62785a7091951061408fd0a87f010c1ff543d8c1616b2a1dc67b0f294bbe1f992eea5e3010497854398cb650de3d8867ea86b1ec436d870ea84b0184a12543380360562032c46b00c950c60098080a05740ac351906ea85f0d84324542d8136034aa15c4c9091950a62238648825701840955427812a026c820542587e20212913c04101090a6e343829a982b19442aa8c14898f46cc91384c69e4b0884792526586ee1b743ca4d0d80d63432807c6db0e213a9680782489c33509416282bb1c3134066808ea524c934362f183d09a03343468083db1a05495e1a89256a84b37ec15e8e84a8471a543488794a8431b7c3ca869509c1507e2508eaaa83b129476c541b8b8e0eaa4b1c9d500e6258aa0cc68b0d12)) (q (ReplayFast.packedGroup 6 0x6540cb88ff06be242a104c563087d06de1c5838d2771063e084892301a224141b9838f122603940c7891d18ba10fc12d88ff0a7a064410681b70afe22443e184651236075e0b388f4836f0424491825b03e624641c5838f09c613943ec418f9226042449180d1120a15042028c71164a21a4433890b11122244083835f11fd041e84e876b10a5037606882930212248c011801d00420e2400b838d036e51dc31f845911e60424491801d002e008c01081b728ee075c2b488ff0412034448280dd0152063c48981070fa607fc47141d78212248c00e8017004600840db94770c7e15220dbc1b703ad096e1c6838f289507962718b3e836f23cc10b80d1120a0e341c78903016247ec84a87d304b6219c4858c712965042608481b711fe14f42a1919683af063c48941098f3a075c47982170b06225c3ea80d1120a037408441d787ba075c30d8389071a11640f243dd83ae06dc47f80cb03cb1fb448841d7923206dc47f81e5249624742a184750f3a0f74068890506e6188445388a5113220d447085830afa1d0c0eb849b0a3518860db88ff03ca492c48e85430f3a0f743648621232215f20f2c1e508ea190c48f879d036e23fc1ee80d1120a0dcc1c5838f0a7a159448e89190ca644643a189210d3a1a8c4838675112a22443f28887114a1cc448d9289294a24243b788f48e631ec406886d5227a24244858333053e529a33ac53d07ba1e74329874312320e241c7857d0962126c7ca4653923214f423a879d07ba0344482837311ce238444c88a50afa1b24310c4e309ca4a1c48d41e59222190c48f81b711fe0794925891d071a063c94b891283cb1ce40f285150ad5079648e80d1120a06dc47f838d071e18843c2838b08da244c32a87311216034448885570f3a24140f289028c871ce4068890507160e341c7866b12ae14f448793b91226194c48886431f9e2474481873120e2242a329c9570a7a034448286530f3a06dc47f83dd0aca247448c86751e062f1446388bf03ae20d445d921492af19ac0db88ff0e72492c48e8543121e0e241c68fe71616190a487c0d1120a194c47982171e0515261c4838d08a911961c5838f251224240b288f487bb0e341c7871f296906de23a81b712421e6423280d1120a0dcc1c6838f041a156c1ee85811122226445392ab296911d6068890507160e34327865508da244a1eec50111e906de2ad820d0f3a0e341c7891907ba1cc4485819308ea246c272858111261fa40db4475871e0e34398890b03261b6c94388f50a0e050489f890e87bb24642ad820d035a1ce40118389002e0e2c1c7891d0ade117448d92890db6242494388f502b2059427185070282391c71e890f07ba061a22ec55b041a1e742728549244216020c7c38b071a46c2068c95708ba0da44ab845d1246034448f879b08ea244c47f8023003a167c01085a90712005c1c6838f0e6224742a78a2128ee240c322862908b202a40c7820711e9034614680d092af03446538957123a10fc2b18c3492af255c22e88ff0a8a083423a891301a2305461a8ca7851a247a61ac9570b3e16a46674c158c3618fc48f86511e05255e48c845d11fe11d448980d107120e2c1468957123e30542f891888abb142c05584e088bb034414680d112061174491891f08ea244c2cf85a90c8a0e341c7855d0e62247461a89110c520e347e7455d9206248c48f879b0ca2242c65389111476436445f891d1176492c29e855c994f16a42cf8645186b0e241c680cb08b11176068838d24322474481847512260a3448f8c3508ba24443158fce986b167c2d48389071a191c065856908ad255e1c4838d0226116484d891088bb0e241c680cb0ad2117244ec2ff048d219627591e290c3255c911455d8c524a9a21fc38d071e3412107c65127c10346068865d041d06de2ae88f482d71b6c94340d181a214f447981b71222085c0b589230f3a160c44988bb071e0e3421f891d0e62242c95387ed8c5a240a3b7cc35121d11961c5838f0da21b3c4849289123505ae1c7838d087e2474398890b06de15dc068853d11e6085c23a8913036e244410780df06f21ebc62e872911fe1e5448c819302d624843d184f32142240a0b5d2650db6242448d84e502d6227221fc0d10a7a23cc10b8475122606dc48880df080a1fb430d8465087e02c4481446590c2219443388970ede11923f6c475122606dc488840511e600842d48389002e0e3448180d322b202c46538dd1044e09cc31689071b2e339c49140d188ea244c0db88f31222008400b838d252e247492588ff01a245020dbc20f071a0e243f688f308aa085c1c4838f0c3618fc48189230f3a4d2444988bb036e23fc925891d0a861c743a18f991fae129448c41b78ab606da9a4cc63253252c28cbd24b12391fb623a891311e6083c10b80df0a7a1fb431f89230f3a160c44b87d5021223ca0dbc2170f3a160c44987e9071a0e3c0db9349291a064448e871b0a7544662b2891d12321a7c8cb47ed88ea244c479821701be1fb42b485651246247494c88970faa0426a5781088fdb00841c48017071a033c22c47d989b6246a0a5c4fd0295083e23a8913123e194447980df07120e2c88c87ed12461e6c10787d923130fec48747ed91e652bc48f84751226037c3f6420f841e23d23f6c7ed123a085c08487d5112e462429f89188fdb) (q (ReplayFast.packedGroup 6 0x30dc61d892d18864cac9bd90a9093e31246188c0304ea2a9261dc5790aee4da497d937128fd0b560f881f921da0b540ea4c1da23210ac29e87870efe15dc9b383af227a30ec3b4936b2306310c60e8c1a955344fc29f8227155144fe1138aa4a27b07c40fc92e52706075289ccb0f0a7e2c32895c42b0aee290a496c577188630dc4968c3aa17342e44f284f517592ede10993dc948744ac2a9853f176d0e3e0b3838e948331bc5218543148144ae5da8543175d31be2a2855b176d2c4e9b68b12983b145c2518bae829305246178c1b057630720a4c14918de0ae46255119885615dc60bcc170aaa4fd260bca410a7e28fa606c5a70b3a191a604c7630c9110ae6048ca30856322460b8c09194610cc9728c0c98134cac6044c9180224cba60bcc09197210c46514c098aee15ec8549367182e324421e8c08982f10dc21c8c16a1b313cc89a4405880a19fa865c3a9074e00442cc83d0a16f150486a50a58f3a479284ec2df28b141fe36a907e9c4b19f4a1d4d91a7760b147124d779aee0b146c850978c6e18f42d650958aee06cc35b87ad0e521da43ca90938c7219046e8508f807a48e2843c557137941c635c86b10b59419e0e38088a0970b0c0bf9162a07f16fc25b84370e821ef4469502785a60ab2810c44919793f9e056925c9c2f0b1470b4fcf8e52409a782c2751de132fe2778cbe97b32f6433f4e138aca067c7824def9bde384a7d9c565018a105c22b4c1380d2304a7d1c55721a93d1e0cc81d49e0b086c8954ec98ca24f4a738c0f5004923b610b88ec8a3b3f442388d0c829b0654106851c80030004004814c8ffb08343fe477d8f161df43884e5b89ca4f7a723c0c3023138f62ab8ec89c53013495e45db8bb64fb200bc0171e8d1cb600b872c8347005c0d14e15802e485a0ccc0170331382e00b91fe9beb005ca084dd1802e504a6e2c017248136de00b93ce948f005c5234c33802e30ca6cbc017253d341600b929099db005c6e24ce7802e48ea671c01722bd333e00b9138998b005c8654ca7802e429206cc01701b1323600b90208c9b005c3264025802e00922d6c0170b59322e84b8d9290cb059c3d5886498e31a5429084948f9b412c3a087cd0fa222a445c86ab0b2a3eca62ec08d186b09c49664c15881e2422607c5bb21252fa608f868524212f760d988fa978b153c8284b3f82ce4692488c91108b12c9601a8396963b1b6c2838fd2831f07dc0c748338a1a0ffa0c3c4f5030d1dae1968832895b12b43b541078a8a041a585c0ed293128861098e28936b2fcca0c4611850a18424abc4e7076522260d0888892a30ccca5449358f564a82499c72924b524a622192de9247114c65e49218dae501a20ec65f083903ce00b80f2923f0dc47384103842e040a0c3c207030d15862a08560923b186c58e46118c22419a331c66312a1246e3d191428d1b1a3464642a98dc20aa248cc4b51cb5244e10390b6904b0c54412491188be243e2b28426921716ec317490981da410213fd1b5102609fa483c5452139241601a92ce92073f9c76782731e2923fe27991f891fb505c1b148fb8f5e48ba47cc0df253923de7448e97056e37fa47ac1b306c523ce27193de91c7044c95c845881bb084419580dc91c319449f348d18ab24242453c4f1195120ce2f788608fd7190c38a86dd066911e6103929b0ab620cc3f58899030611e2444c2a506b121ee00b8f87018e0662434c4c912fd219e01c85bf1915218610c865101b9208600b87b122a51fb6a07887b23750e2627583888fb30a0414847d38e021c1c3ca47c38972129c7bc41e58f161df4387401da2a2421c0f2801c8edf26f457e476d8ab626f23b5c4b109363e8a24bc4ad0956125c7d447438ab61d22398c53b0a6a1ca42ba46c78a26311a06ec7a9181d005e06e80168d4716fc1cd46758d4a4f2c5f446538aa226f2321c7b10e1d18860398cec8b570b4c36245a9a7ee34ca2d2c6dd1fa5119636a84648b3f1d8432540dd81ba4f7a2bfc7ad27b115a692f908a8a9326d467144798f3a16021b9c141260d075e1b981d688eb08449e3440b9b7a102c6e9446588f241fa21fce57094a38da205c4a51bb9101630d91ee87bb0cb48a5438f842633121c6c7a3168d0e2e6fa8e0b057638521c4c16717b9096e3ce86c7211e4a52104c32d1f89075e32a92fc836f17bc81f416b8a2a15c206ec1d7036e138c0b5820904b60374280892884b70e241c583f711ed082627f84e302d613f447e41b7926616ac2cf85a90b4a06da0ebc4e5126a23e20dbc4f511f5041e44c8835020d065e7518f0504e236da0c7c1f90f2904962df8685053620844689326821304941cb8845207621bc3da840b07724afa06ec38907160fda068c5432715008e3d693d48043084419593c6803b39a42538ff4802f0374084892301a224141b98023003a00841c48017071a06dc489818f01ca51dc0cb838f041223fc1068c1503ae116448d80a908ca246443088f48413082401083890ad2032ca3641d7871e075c448825a871f0424491801d002e008c01080dd036e063ca3b8209123a0e2429e854528da032c47f425b91ea13ac0b3801d002e008c01080dd036e063ca3b81970212248c104891d0b021db448c41d7803a005c011802101ba06dc0c79477032e0344482891301ca0dcc0eb87c2832f04244918209123a) (ReplayFast.packedGroup 6 0x4cfca4386890d162ae43224b158db6141c38b4b05960a06140c08df8960b33fc0c18ce481c7038c6094ac981c648e2560c0e3211d176e07185da9573038c71247d381c61f4a077c0e301dd29ae071946a9483038ca4e43b581c60ed23adc0e30eb50d56071835493fb038c89d49f381c648f204ec0e301392766071946091cb038c7d648ad81c64fba3fac0e328411e560718bde8f23038c8b2478d81c6508a1e6c0e307991dfe0718ea48e8f038c932471981c6301a389c0e30e311bce07187f48d27038c34946d381c6498a2c9c0e324e5164607192828af3038c673457781c6473a277c0e321ed131607188e48987038c886449b81c631fa23dc0e319890b8e0719088846b038c821420381c61e520f8c0e30405055e27289ca8293038c60983d082474a0452040e38246164c071412382ae32c2071c1571962038c0a491130dd6048c657936b26d24bec65d89d91849048e0f88123197507c688986eb01c60524252868327f6434464a803b188105a623d86d30989055e2c88157098632bc2c8815701c60f640a4936b26d24bec65d8c65184a1a140fc84ef27f5055e2bc8f8b02d2138c3bf85790f1a07c411a89f304261c3c2bc81570d3a1adc5e492990f3a1c743a3423583e2138c07183910efe1e343c8849905c64dac61382e50e2d07c653584f50e2505a62bc857713fa15e42bb84f51785038e0f881571966322402188ad1912055c6598ab9088208d40918cbb1972328c65885b90bfa05a40718cae846b32249c781f082d3048c6448cbb03e24e1c64b84c3093632dc271812319761dfc2bc878d0de61c3c5e340e383e24e1c64b838302924da497d8235184a05a46328cb1044632dc07190cd1e552ae6644877f02461e3455c870f029232dc5608cbb0de619e40ab8cb30aee513c2b54ac1991232c455cd47903e12ade96c939e955300f408990d701a529fe837803325b127660b493fa8bd71bc452e41f197ea07c42f58cb691070654777479185c61e446498c2f09324da4661479185c612c424d91ed18411c4e0a48579163213ac535420189ca13d44ec41fd972613ac4eb41f98b7e220a0f8c57903e207e42868f8b17f2094465b41f982461e443bf878d0e2107c609187910efe15e43c68c0502461e4410081fd0efe15e40f881f90f1a1c4c7c58c7a94d705242bc89a909ca26aa533c2db06d51e46170935f0f2208043bf81f10cfe046414a496b8de22c02451c11f08fd1b0e2d186c28293052415991d30292228c159879104021dfc0f8867f052a43b4839811882930acc0ab8cb322fe048c0a488a305664dba4b4d17105ad228e091878d0efe1c444518579040207f40f881f91f16143463d495980220912451c8a3056632dc64a82c3024642ec1288bfe91470acc0ab8cb3024645fc451495584ea4e52451c8a318960b0c60d48a3857e0b046174883857a45a218ed05f108a206408f8685193216fc82f829910960c7498947f9864a0c7c4e147878022091a2f4c11f036217a239fc0390ff115ee090847f8072053c870839685ab16d401c839c8533417c01c892482af048c3bf87870a7a055c16a876882af055c23f829926f911fe29f857708571554204c55314a50b5616a847f195e4da453342d58c36055c21585770af60a649be863f05aa291452586511e522b7216ac15705324df4215863f0c3615dc2bd8545041a2eec5e58651237a2b7214cc1570aee156c82c4157853231040ab853d05a90a662048157085614f40fc81f10e7e075406582990aee14fc441822712a9220e29f8157053215dc2bd8883044e2c5a441c53d03f207c439f81d50152037c441853f02ae0a642bb822716091026215853d03f207c439f81d5019602a445189690812055c215853d03f207c439f81d5019602a414c857b12b2089c58049598f56256458a8a6b12a5256615f82b9230e20fc41b87d7105a422c4b5921b12da0d7c4ac496b977e0d7c5a2496982ae0a642bb8543044e2c6a451c5770af62eec4b480df16da220e3d592a888131cfc451415782461cfc45181570812220c01c802b006e32241fa8be505b6302a441c4091976055c53f82b30a7a07e40f8873f03aa06b421584291552322422883f5196e25ac3ef88cf18160b6c164816920ae220a4b5c2b30efe15e43c6896a95530acc3bf85790f1a417c42787e112d7053c286896b05921c42204c40902ad29fe39f8a67914612ec65d415782ae1dfc3c6870e92d715e42bb811b091e25aa0b4c6810d061a148878c6682af055c16482db05661cfc0d685791f16331c6148c4518d212ec01b811f029e1f6c40c833d05e205a20abc3610e7e1dfc2bc878d0aee1c4c7c58cc7185212ec65b8157179a150c5ea473f839a1cfa2b4c013003e057214cc2990aee14fc53f8a67155215a45464aa98af215dc5604a7f86c225ba2b4c29909ca0c7c65542998aee2ae42a18abf085614f40f881f90af62ac454487ab0532075405480cb14d6252a14cca890af22adc1b08a650f560d7c53f872304320a6453a81fd0f1a04ec5548309052e15a2554c579156e0c2c8c3883b0fca0e244c74a43957e150c55c496f8aa614fc56442f592d2154c4b742998daa0c3414c82f506f906de36787a1036d10ae2159118925b51d45ae89c506522bfa215c42b06c244aa215c577085644e452191190a7a15ec5548c1d05aa)))) (q (q (ReplayFast.packedGroup 6 0x36ac13b8f729bc34f7c5a643cd8f621c3c3c783cc9a1f09441258d0f1b1e09d473e4db59bc23b6c1388f1e879b1ec4387943507990d3e0428ea709de0d3c1334615859e3ffa1e6c783079909a6134837714120d3c8dd4301860207c2134c37704d2027430a91969a133b8c1288d089a0336d4680827522b934066bf82731b29335e5f9925c995b3404656827719ad49762618242a4b70b84925c2cf24f1490616782db061148f631a863b01b2450a91dc7530c12192a91cc7b10ea618ec6b291faa45f05d42c95051a76a25ec4e1905113c1488e4f089c312ea48744ed4c9799562d22160c21b06b6027215fcc97057e0b0472b52218cda05f286bc6e10611332e1b4938d06d5044601e90d702212b06304873681430284665411182222b028c4c3490556169c4424299897a0a628bcc36b23120da2489c21b06d11d0e48987a322f21d0a847c21b037a031c38c8cae8dfb1e8437e473386b21cbc3994e6da0de39b25a7c555211d15865a48a250ac22d3a90dc17f1ca9486614f8368a42f0d6447a50c38132430c96452158e520da276bced720c5483e1ba820318270b8c60951ff8e5e0d6271cce390139390e8ef8e4323e6039c0f851fb9ba21c3a294c3530a52527a8c4c2c906b13aee53586449c2b030470a4a098c2a462227ecebb141213f44ee4fff8e6a3ffa8f6ca6b0e6d105622c845f082a15ba7d6c1c71f593ece00f83f50e16141c7d9848f18652b0601e8d85158147963c880d6a3b7190431c86e0a39f06840f8812f06b146f617d82ac9ccf006473351bb83e2465e1808202a3130d4413451838f1a441a8bfc35906d145d62099040a2e3384c39b42a5854a365a8b4d08d0b3249e28b2c7f10481458e10d81d4a2bf1d5439492a3108143363aa90cca2b3471c24651538c6a1ebc8a8c63b0ea6450e3708202a2831e0c1a6830898af0d941538c569d470ccc838871091eb23d41b44ce19d463a0c15e8df899af335c67083e927c944fe0638caea27744ec1fd513d8b46441a89dc4010a0e4efa89cc6dd066615fa896c7ad0e8d3b16117823100223b12895c4e3274936e6261824699af36e46e183e319ad446617f8202a227087419e910f85fa07c2886d01d213a456a87bcb6d0a822d5a872c4b916893b9e5a284bd22513a2e3c194811c071824609c72f0b5925b690386e30b5923b67018c131d163b9a3b8c513201e142a0abc157139213ac5b5415789ea055a37cc21711da1dc437c43798cba0de431d8c9285eb0bd429f854312d9357e109893a99ef005c3be47338e6616b265dccbb19ee060c6af50e38e5a4c8a868c51f26f1378e25384bd1bc535e62c891069ae735bc6bc84a51ae543363af8202941718b450550a9869e06f41b450a78aea4c4422c508f97aa156c5265089897a12ec7d5506f896612d42578fb4a0b3176c1e846e18dca1b842d650438e5a40ce0d18538a033133c8ad4fada666034c0bb87909e57184c1014eef83e2481c0bb4ea58e061c241014e67803e05da730ce951d3a12e46fc46d38da6070c0dc8c949c870d3c050888c9c730d3c0f840f383ea07ec07991db216938963a9875d04053596382870d040534f60d992d6995b35946568d3d07b63512710c64b0e4a16b270ed3b1146937ce3d890711b9f37443884d77815a28926b6d0411a1a2ff2673ca6b0eb6192a672c3fb09a21002663c7830afd033e04b80ce998b12f489686a28af735b46d38dad19e615ea44ec5e11139330e6498644997706140bf8e6699732fcc349830514d616b265bd42722b532ce04b927499631b9c0ba87911a0932be1238199191a07c2651c7830ef21c420e4c1c9037e07c2389c713210a15aa64bc2bf1bfd32560bb81f08b3f17142cf4c939ba211ea644c757283131fe12285e10e264c7a63dc79101a531a67e987150b8a3742633c19903e1319608a810d03e1312e2e58e209893373c9854c45843606740ea4c4395f2139c4d24c418e5a2ad24c0c79100490ece4c28981131226341d9899098770dac87282ee8017002c3ff4c37a93619e2618c64d09c130be05181f09853068c29b4c2780361252018c72d0a65002e01887df0f9e002a59ec12f02ed0afe15f82c31da9042e59e92d502152cee5b3831516752be658189ab062a2be253fc27714fd30966bb8df2958f14c455a41d78f3a075a55ac613084d14be297818e94b714c42134957958e2a8455a8a5b12ae29ea610c72d0a7130760478a7e9837365c01284950186105e0d18417014d304e70182c505723d2a15acc13057e0ad470e4c139c560ae47964c0b9d9e06c46c34c079afe3a740d88df8946f156c2a18a36980b06940d080249807028c21243df87be483a09cc16d02712ffe27591e697f3365c08c4bf58436164a1f6c21300f20fb25f2c4f502860c843d5936297bf0fbc43447f180ce018c0f8479983ea429c80a865f08e50eee09b8699077501662df80350d0a0e0c08f84bd20be07e415e8843108a212c10390d1035e20644548c99053a1aac0b2871f0f321d2480c88bb286201643f84bcd822e07c25e5c5bf22e92f1e15e8c98908712f442190e10d452eee26e816f02b92d165a28bbb1cc212dc71c4bbb893e12847214b45a7d639b2091c1230de103de07b90e28c4f2d1454e8a950c4e2a825c4c2c524e12d168198b890c5a2e9a58bc4230842184c29b46898b8a) (ReplayFast.packedGroup 6 0x4400c801b0fe20d3c6e486810a92423c67788f508520d2c0d49279049e17641c18e791d1213041278e770bb216c445588b10bea18bc375873915c11a0613f8113005219fc14692c7016e0d3c32c810d1ef62cbc0b880190f2604543f88dc90036004412785d90b620e0c3c98ea91cf2243c8478cef005e0be447a842907323a247ff884509831edc3e592c30d021a1c26084951d950d3e14680290cfe0d3c13f457185ba0cd22a4c445213d0d3e963895884ff0a34014867f04fe0d3a206cdd91b0e093c66e434fa7221e2c1a7840d165d0d3e7c393910f261e141a785491a1e2cbc7bd8d0105f21c6490b434fa73200647bd427f851a00a413cc6bb0cfd097638892bb0e2d00a614687970ef61de43c087af0f6200a4089834f04ba09e494382e11d7d09e612e8d451f8609447b2425d84fe354412e8d551fd6093c769425d9f7e0fec36082e107063acc43885d9049e39fc4f38c65061602a45d081bd0ae209e4704836b06d23a4440882b305be0d0441e8ef117d2402c12e8ad890e33edc0178ba1166a39bc63281bd0ae20dac1b48f4f05660b7c1a0811f2012331443846c192261b0477682511d411b06127824b1f0909fe08a810d04fe279c71c434f8052044c3c0877b051a1b04489834f11ff345c75c8273049e3c32360c28d0ef61de43c087af0f6200a4089834f06aa1b046aa8b3711fe2b865d08b3518ca06f42b8836b06d20acc16f834115c12cde024844519de2cd46324ae1870625642d885d9049e39dc6ff8ed517d23a224accf1704e63b42360c28d0ef61e04014811306aa0b84146877b0f021ebc3d8802902260d3c1aa86c11d6625645704b3583e645e406080c724e92b861c18ed11cf217642ff8ba11bfe279c63281bd0ae20dac1b48e8905660b7c1a08be91da9279e17e833c92b309cc1278f168d830b846e44355869e1b041aa8913a11a1664876925b04850d561aa890f9da2094474b48ff9aaa3722360cdc921da4234167859922d2090a2b8c1bd06960da21aac27306aa093c1258f0087c70acc360435584e608942d4824d1a350d3e08a810d04fe30042d08115021a33d471c427f98021684964824306aa49e205bc0b71e1609cc75c40b7816e09cc9228dc8816f37241f18f16805302dc6aa827f00520b066e58ed2805315c413f80b71aaa0a343d787b11b324e443c083bd11fe243c6c18ebd1a063adc2d88029070a17f4047834f1d0e088c19e82f1067e1bdc15982dd05823b046fe83690d0a326408f8341103e48443df85d300a60912487c27719b123fe9c8928307061e0476885b10bb20ef476185fd069e3a2419f86f705660b741608ed51bfe0da41a08be89137343c2a4457184fe02dc6aa828d0ef61e043d787b10ae217962a48d0f1a0115c69c88d551e3e279c1a7c3491226027213fc28d0f021ec405b8117021e09fc1a74481980a0da213fcd5504fe38e46cc427f8086355402e833d010a05d41fa827e869f355478f8043069e4e5c8ee434f91ba35541fa8c4704ff3e2c8ae40b7851a317c3bd87810f5e1ec41a7889b016e09fc76983fb2722120481885e508b2426c5c58b49171a08641bf883f113223fc5c2448187f6256459a8f72881b490432a427f84fe05e42cc840d20e63dca13fc89b1da502de1468c5f0ef61e043d787b1069e02dc9c883fb04fe0ef42b8848115c22cdc4878da8966f09d44878efa890309fc1de83fb27222cdc570890f070633546d98d952336369c2d885d9118a207442284810caa1f2c16786851b392cde1de83fb272203ec5708b37121f40c42f2c2db0bca4d7453383650026166c622890f08452cde13a8d131e02466c7af80570b62231460788450f6e195496182e7098214447064ae186162cd44acc309059e1956118822f0b3225622b8c28d18be1ec43c0834f016e09fc1de83fb2376144c931427f87f6116484d8ae116922e0c072865504fd02de335828d0f021ebc3d8877b069e226c05b440da1760c2c92588dc874716642d186bc816f2cdc05b83bd1b3242ec0bc9073059e166493c88dd1a6502de2d880fb08b2426c1d18d871d523b0c01a83990bfa023c422884f109240ec3e888b3081a02dc3178515035a153c2b88ece966f376468f8ed104ea42ec0bc8f170b320ef483982cf08b249e459b8f70913732b444d8dcaa50f47247e14dcb9aa2093c7f5489b995a045c08782251b32226c7f54cad995a4a0a66ccdcb049e3362941c2771b8333741278dd8995b045c0878277044a36646ec889b849a3c7c8ee805f0482168417e80a103e10d3e1a7889b195a35547694cad91363efc1d18dc0913732b45fe8d551136341c922c3e31da132b69228d551959491683b83a382f216648ee434f844a366492283a3069d49167df822504ee226c9228cdc995b36641d1c3d71d4e09ac2cd83ac869f08946568117044a32b46cc83d71d4e0d3c13580110745412e015904aa5030cc41958a30a4eb323419e5273a4ca15ba938c33106562d4a932c36b06d20b247ff51238b7612dc3a091229b9334641398d069a2f340c1398d16970f2e1c27589d491373ae413b8dc880b3226c02c4f5f9ebe369c13a8ef89a673bf46d582751ee533566898d3304ea3352931c4bf1fa244aa92fcc471f1549761bb85ad0dc21a4c93c51bb91ba0cf468051978d0a3b528aececd1fc209dc6ea4f1f9d2e)) (q (ReplayFast.packedGroup 6 0x16d43fd85f484bb0dac1b2819d21f24cfa114c2090f621dfc01487490c7a18dc1148dd104ba373c634863f1be60bac358850b0cb2045c089810f28aa2fcc3e98d0f0d8e345c22b422984121d243bf80290c7a18dc31f87b1182e0acc10487490efe331437180290c7e18dc63483f5163a01fc03e83d70f620a3431e84290dd6186c33581170226043c6e78df305a60bac2e98f47255e09042618369276a1a34178871b0e6a22bc1148b492212296c56e83951d5d2d26114832b221225ec8f789fa915f2d2443885b50bea0e5445793771cc1331614680290c7a18dc8f98a091ba22ae2371c20900521d2431f86370efe18f43d886e3182f0d941ba8a238d12373a371c74904121dfc0148453088e18dc03f807d0f620a3431e867b022e043c3718dd11a0a09023bfc1130e9200a431e8c1725721dfa50cc9af16664dcc511499b95be28649b9899a8eff2fcc1048749005218fc60b8117021e331433d8d650f620a34382863706aa317c3638d650e0a142c3bf836b1a370d9491783348eff115c64f83331a2e0da468781c10b461dfa68bc35b210a15ba689c9f50a8627ea681c165234933160878117182e1d24104807d00fe2fcc14680290cf63594504863f198a0dac19a89f31e8e06644898447014d331614683330481325616f8688982f00a4104874916a718f431b863f16a62e8e16f92b50d112d4e3d891fa9493171495a8b528e9300a43a4931f14922e8c08a8bf3051a31c25e0d2ff1e692e8e1048ba303d61d2410d836b06d225445f48028974700a45248749263e0a340f78c70971748ec3e94b53a4763a925a7c0a3166f23fc0124af197e61f4a528c23502b129260148749263e0a348ee4a379b7a09c47834a3386a60da40cf90dc923713d45c248e789de32523a4c0290c7608243a986351ba215865f98ab88a53523c60b438d80222e0c07142098a522e2c2b08cc5067e0b7418580290c7a18dc31f83770c360e342288443089a19ec7c3885922c60a3433e93b506d2470c3708b3704061c6c2f187431236082451987a30e9228bc56e47498e92239c44c914494672dc44e893731461082630d837b23de1e7c41c88bb0e8a150c519869f04122922519cb4f14a1246e9da8a3714662dcc5c0891b13a528de1bd883703fe1bc44ed8bc118fa2bc24edc53f0a8a293a3a1c4e307fe44aa1c6c52917161584662830b005218dc31f83770c360cfc16e8d030b461b942f183fb17fa44ac55c871b1a1e0d6c39a93b513b60e345a98b550e8628921c6c37b107e22641c68a3723dd0e365d48ba3071a28f2687d17106d1340e2948b8b0ac200a431e86370c7e0ddc3708cd90b5a340c06583690e5e2ae2681c0290cf63e1c146867d048a483c38c8368998b00a431e86370c7e0ddc3708cd9198a435c55c834d21be0da41b282d11c2533162d68cd9198a435a66ccdb7272133560ba90630b5a331691982a706c931c6122801117061fc22b0cb8b06ee00a42b085c7247614a46388ab90dce0a347e8883298e300a42b085c724762e2c1bb83ab00220a3455c86e5048915862948561180b0d541fd456197160ddc2948029051a1f2c98f835517fa44ac05b830b05fe0bf41228ab9002228245c1871924ca32ac2b040b7a63e0ddc12280110032019c5c191df0e320dac1b49141016d2e2e0148b8b0c7e14a41468c7108a2110c226939103de3e1c6028fd10482090c2f0883300361c642d184e106d2470c2494cada8321af2638c529180a303e80e83fa980b0cf446e80290cfa0a3466b8fd104821e0c008801921e24f125c5c02917162fa698f828d04852e361a98368971700a43a987af051a335a5c1ccef1f0d14a60878117005219f433d828d00be4abc7e891dd0482317c2cc85a10bc2130c3e5923b0a52110c363807f07ee244c0518e5f03e12d267808db304e23a7a1cac5b50dda0e5252dcd8f1b6a3ac47748e070242243e0d8847e845751f4487831f064e2742114c227049a08ac1148db514b60e64422881905363bd41388da294b73c241388dc28d8f3a9c80b8ab514b615e4709908506d114a614691dd0b3200a4957867d098648ec02f82411fa2043c08981170cf61b8c489807f0d8e143c14692af022e043c014867d23ba130c02f82410cf6044c2cc923b0dc6244c02184570a5207c44f380151fa2168c03f86c718e200fc3e5912b07be3db435e801d24e2275a4edd05113b52cde370925d241e0cfc1b482dd22c52b8602194248dc700a431e86370c7e004c00c801f115647cc0508a091c86080c3708eef1cce1b8c84b4ad99b9a3c849d98de492270ddc3e58025191a23fc0f8490f8cf20cc419689a291ff06640d083689157029c0cc81a506d121c677c8da704e23a52408c5c725b91f2e1bb867d0cf618d48a847b7a32a361a3c9cdc5004a16446194781976a2d5c51f820917651b062b7946c8d030dd40f8462f81c644ec0a445d98f021e4c33f454985be0cd2260c2db067d12163bd8d4286ab0a347e8434f890a2eca014c28d1fa200a2160c5a107a909fe1b4836b016f0a7c1ac402984fe044c05b80290cfe0a341608d5105c21e2c36042c184fe044c16080b7851a00a433f827f022602dc3c9878b05c20d5205bc0290cfe0a3413f92c7022623fc13f8113005219fc14692c7016e045408686590cae1e4c3c2878b18be19ac5978f7b02e2) (q (ReplayFast.packedGroup 6 0x544232833d06ee0cfc164879306160a3409181150092430c59a91e482470da40a8828d00523e1c1ac83bd09c615d429c8123150e2a1494b8a8c93271e4c4c94999877a0d624c9c28d1fa20ffa1c6c15d071a11343c9845103de18dc2e38465061600a419f833d21fa18bc16e86e10efe2ae41b4873509161bc21c6c15d0b8e192c305885919d248ec98f867d0cf61e4c232833d06ee080c373838d1065152e4cc898d0a96264a1c6c38d07a9208601488e88f2711940ae830b0052045c089810f00fa01fc19e8ae107ea0cfc1bb8c4705ba23a4317879306d2443c0d28b368f2706648b186c78a7a1bc2317ca91130e2a4c9278a888c23110c99e446582ba0a343d8862f08ca19fc2ec81510cb21b1c1b58335043631c466c839f0c22315c41046c78f62119433f8659051a2fea321c6f10d8e261c5448141141d1836557911688cb18bc3d8815d061600a4146867b0b8e190c965836b06ca3254a52860d18be0ffc27187051aca421491d844d0efe04ec36391af12de119454446c78de22a2c4c3938b1525190e0ae85c70cf6186c31787b106160a3401482dd05be529430683ff09c61c1497281ef1aca1c6c504923b0d8e1dfc93293b509161bc40c48a928c1b171c3d883ef0c8647ec3c1878f0c1a18dc30588591e6a0e36008838d1706086c8bc462f8f620574146807d15c20fd43178f7b0cfd18be31792cb192a1faa317c5c70f620b7c8fd8637287d0d563c986f10f3a2a4a114c98b09d62a9a0aec229067e08a41b58365033a0dd410d815d0f62431c33f865906aa18bc1fd435582ba1ec433f802904520cd41b2815106d606741ba821b06160a3403690730226043c03f835503e232341fb816305f6138c7258c591f660ef484d8a10845308a4602426993162a9c0b38a108453057416d82df0592045c087807d00fe09a419e8377022608a422c82fd169e07c247fc0a3004908a619e8377021e044c08b828d23ba0bf42d081f11c7223fc11488ab004928464c591a51509244e6378a108f271bc48f1898684d31ec419994a50bb219fc2e887931866399c47788ac82bb0a343fd8a5306ca0dac0ce821b0cfa19ec1468113021e01f403f833f0b260cd40b682fb122609a43a38fff1156296c223815d22c5296e33e931f25f23a2c1f98c5e94a7301433e867b051a045c089810f00fa01fc516833d06ee244c13488ab0146443a516c28d14330ccc9564a07851a3f441fb49dba2422a12068d27113860cb44ef4029805203449ac918527220a342e482312206004412282410bc249024cdcbf3022a31946db9164854b3e1c0f78119054a4592457c3c70792410a440c1a30a69122e2158add091643d2215c53f085520560f980a719191f8e01a924316491d26a1383d48dab171435e43738b8a32b2114c1a31805082636e8a6b1d45075e2ad8a3481a3034410487b100521d2431e86371b9e31a46e881d7198a08a4146863f0a160dcc1b5836905a6528c6f983751ffe102455c856f08bb0d4c36a41d7805208243a4863f0c6e034463484e304522c7466287b1051a18f46e88dcf0d3a0dcc1b5836905a637cc1ba8fff15721c6c40a88af0fc61d140eb845d19020c645994745a24246d48f587448fc715bc9da84e30fc622040eb48af99b22542440ca2f105734bc414cf81049e3a7240ac3c318bd1f8e1bd883911761bc43a2c61b0f561d144ed8bcf0aaa294a1b9c7b1005218f431b8dcf1ba218fc06581ef0cf62ae4511941905d60d6c68741898f3a464a068c2090e9208a43d8828d01a2062438284e3005219ec185863d0c7e142c1b9836b06ca0cd4842920f0e8e33642d1871b1fa2138488d877f0a7a11345fe86f115fa2d344e1935716a90dce104874904521ec414680d10312142c38280290cf618f431b863f06660dcc1b48375210a345c9078d6506a6102436ac24122ca004400c811527424f6a245c5451f8a2f3a204c3cb18bd0dce16e80cb0436180c1ad877f03de4e447c38119089a359438c80e700a2343c245802483132d4c01440d184121d24114830b0f620a34014863d0c6e18fc30d867b1ba20dcc1b583652596180c842920f192a168ca5291fb091a3f4427183fb089a1dfc09d840901a21b5410987e30312059c5bc946716051f8e3f187e503fe22548fc8b6918fa2b7a36ac9cd1396274c9c089a281a32dac4e48b7301a22db2204c4090daa08441bd883b107e1f9444c818902ce49bc6268bd68dab08641bd883f11321bc48fc853f140d1026204846584220dec41d88370fca07fc89988ae8813344c890437380521d24104867b0f620a3431e863705be47ec1b991f3141235921b9c20905be529419982dd005219ec18582290f621d24146863d0c6e18fc6e891fb09c61b1c3bf836924ca4ed41ba8d650e361fec22188590812075c50c899b06e211740b2846516c62dd451680e506e51196949882b1052220440a846518fa2d9222ec9cd1396274c22e897283af4ed45968a2b16d62d844e48b7315b62db40b286d5032a075a204c37b107e2264378897b0f56296c62691350811296e41b81ff1076209c4579293167231f456a48af95d231f45dc47fb9fa20fea3bfc0cb0dc73e1c8b146c785ba11342298d1716160fec0f793911f0e0da46b287191c26437c1ea422980521d2431e86370c7e08243d8877f198a373c114825c872b) (ReplayFast.packedGroup 6 0x7bc1bb87470dba29ac1048ca321f61a2c98f869d05d6138c687835b210a4ed4946920322422a4a0f7c1230f62124433f84c3051a0d542a585670db6403c35c82eb0d620f2c31b90970812190c0f7836906ea345c842845d1571190e08992b91d4e190c1b48d17210a51b2321c35b1a1e17665f982028acf048c3d884910cfe130c1aa850b0a950f2e5f983ca8a971ec401484910cfe1c5438b8c690db21b6c31b860b28ae21649a683df098b2a0c54d8e5b1531130e6fa86d90afd0d56091835509c61ec401484910cfe186c14684c30c6e18f46e88dcf0d3a0bac35892ad03de0da49da8375210a2ae438d874515262a24517920283df0d6c0658d0f03de080a261d31f0485124632b865920e21df21e5c6b917150d5658e87b10e2a3e247e994970d6219fc36c943d212e2164a1f8bc126990b8e92684911ffd09765f984c28247097427182e302461ebc1858029051a208c1e58363066a0cfc39587cb0e8e1da429e815b098a141c1aa854b0d761bc450e8cf0898b048c3d7825d10460f2c19a87cb05c60d8c39587690a7a138c18580290de22a2c4c38a89141e059c67d43cb82461ebc0d984c507960cf2262c12303661ebc33f8bf3079f19ec31a87632471097609187af04ba0cfc19e83cd83660f2e3e5867e84bb097419a81b30f5e2434490867f0db2338a171c12306c20b8c19f43b399562a0a171c2e30e0a048c1b0833506ee131401487cb0e16138ca02821b0f5e0a340a8867f28161964974853d03a6159c4ed841f213651e463842e382460d8419a825d8dba2014490874f0d6a333c896415d837a3192091c12302ba144c0ae833d06160a348778821005232ac317415d82ba0dac1468333165e057412e82e307660a3409187b106d60ccc1b4870507960f342b783751aca117433f43cd86d22cbc84243cb98be196c86383cb0c7a483a1d9c25d02ba0ecc17143558de22a0a171c7b106d60b7c1aa870f047f18dc31e8dd082bb097411f8123061600a4171833f18e618bc16e815c85c700a4091825d047e0f3c10d80cb0232039c0f793911f0e1c64301828d0f620f3441187050a161764199836505c6459c321877f20621c7ca368427009a4f6a38fcc2b0e6a421461c8ccf157238a42e8464386ca1ec42b2864318b205447e8844d17f9190e1a6894120b24a222ecc0cb03de3e1c10d9164879f2a844c48a8324de2a621e6c7b1047e097406581ef27223e1c38c860302460f3c9f88c1f0cfe32541e643cf847e097406581ef27223e1c38c86030052048c1858def079e3eec5508a83261a2a6212ec25d067e0b2416d82dd05661bdc19e823f0246144c14690ef173a0bc40148ecd1fc6352c7278f3f0b82326401693448a971bc403c898684bb152c1b5833304ba1ec41468b2f0cfd152e12e823f04361ec4146867f0bb21964638425d851a4c7c12e8bfb06d50ece091850a84bb4c7c11f828d04362fa41bb8c70847f048c2c6825d0246144c1468113047e0ecc22f825d067a048c185802921de2e74245c53d07190ece12e81230a26097419e8377047e18dc014863d0dc22ae40918ea7051a477c33e867b067e1bdc80b830b21de2e741d992650916190a1d9c2dd06b6384c1da90df003a4bb41ef8a9884bb08fc0918ea70226045c14687b104ba010c042854b0cfe17649cc84ef0e3e49941d9856f08b51c7e0cf81c10766116a2a5c12310f209763d8823f02463a9c089828d04ba116422f83bd07661594932425d851a097450c836a84bb186c12e84e3047e048c087811700da00a4285854b0b260d6c0ba83348a970c2c1b282dd0666384c2a58987152629f454482130e3e25bc0c4454b8de246bc4b78d0314e909763d8823f02463a9c089825d08b2117c1aa8565076719fc8638c2286ab1ec41b582df1ab509763d8828d23be18dc31e91fb05be097211fc23f024648d211fc1231d4e043c0898117051a00a41aa836906ea0ecc19e823f09c6143c0ba805f1c723f4435d8c7f24ca317c21085751082244c4ed43b386aa28b41b54355821e044c08b812306160a34014823f06aa0cf41bb851102ea07c47e891dd0f324c7c84d8a95150a452c5564355821e045c1d98d1b047e0ecc38284e30246405c0878113022e01b4185802905ba2fcc2a5835503e61e640cf84e109264ca484d867599562a121aac1f103aa058c29e83548a971c143d88e1909a219fc6b281f114d628cc32543b3847e1c143d8882309c6048c80b8ea7021e044c08b907300da0c2c014828d04d21e4c62f83b306ee0ccc1b2819d0b260b8c2bc816305f609ac2118fff2136186c2a58a830cea29722a5d1a50a950ece09187b1047e1e4c62f8029061601b4271828d12ae0ecc3ce8a7723c51e4e0308e1907a614e698f867e847f048c185828d047e0cf48778113173a00a403682691b9a0e36378862e847f048c753811300521ec411f838c88cb14942b5438d8cfe431c70c939b07be426c54a423f8f62048c185828d005219ec98f8a49286a1c3c97686dd18be0f7c4ab8a83210e2a52091c38d0f2611941858029051a0cfc16e82c90246264c27181510c5e05741b486f10a7a08fc4cd81a9251908fe7c3899908b50576363877e8247119419e8377067e0b743c9815d061600a4146899309c6048c10d8c710c5e166411f885110f61b1c811412382ba264c1f78c5f071a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c968648b7c8d8f13fc3634b0382ae0cac18984e513712b7e935904683ef07dc5378319130d2b3e90c82ee947b15542a98a3c955f00cc01b8d6e94e7262c5558d3514e52a863c187790e1d21ae556898b10d62a12503ca8f159626545038ac295371164868845e951b127c7fa4a8b8d7e2cb418c89c8874b1eb41d24a7b8de2257253bc57f26c929c62ce864494bf50f422b4a5b948e11ca52cc78508e52956295852108ad1d5e2e2875714d6191a529cb571766278c5d68a078f4a281a517c015222928b68ed8a238366389250ccf41159528465ab8bad10ca278a1cdc5b507351bb6447902d25d50e6e376839a816f1ec41bb86dd0e8e0ccc05b87ea863b0af418e438f89d60e3a504c4a9209505362a2814c940f0cbc65f43bf877e34321e5c77b079512d625a908886f318d41bc43ed89fe0fb24f2c0291a79210e01c884293671a3c81340e781ce391a433c4bd10cd255e3d4895692ab00d44aa49b1809242f24cdc7a321b1266628f84410b36109400f89938b3a124a136c2cf069216742cd93a304d92646014828e930b1e84945496d870a3c924abc5f1233913e627c827e890f178c8ad83bf090e425a492c4711fa1244e7a18e5310863fb247ecb5d16be1a7c5ab48dfa1563f8243cc4ab10f1105685385750d3610542d6487b90f641bc79e4397807224941cb487b9f563ebc25d8e3a90f312c473642bf857e4a92379cf551c5612f47ba464391be1bca2a5c54b0c86154c5ab485989e20802420c32b134920ce9a08df105352096646830890433f2c6eb842f1f31204e25190e51f510efe1f983be8f3f0cb419589f086530ca45b8479386460c844fc47459ee63d5421b8f6e8e3f138c9f4471995ea0c3419089b08e2f04cc0f846f3938a0c4c4d946c789e2278a35fc32b062626da35ec7b10e211aee6e68fdc8d4b10d460e46578aa62d7a2a5d1d90a96195610989c48c87155c2a545eba2523b9c8a38b448acf16441da454b8f3a464492a44c38aae15445b9448b970e139c27f89e48903155c2a88bbe88bb1b6c9a34421a4a2265c9808a9081b318ec3d78ce301b2481a1ecc96d04050f365f583d90d490f2e3c186e109350e966e891fb0e9a080a179c0a308410a96946838c851b0304063802484f30d341648794831f067c0c7426b86d62fd41b2412389c6311c09141f786560c4c4c241efa6b63c620aac21b021e01f403f8c6682a7054c0aa8024833b1e943cf8ace831f07dc0c7819d23d907a610d80cb0231048e09184e709fe26420d3d30920d105ce024844f196505c60468a7e82bf4f7c5424123931213ac54d40b794d617143a6864a805305c40b98123051a07bc05b8655005207fc1468bf31fa2057c66c81a711f61e2c32b86590e860c241aa81e924f63b920f4c513073e0fea0d3c02917e6057c66c828d1fa207fc1b58365043606748a0859321fa1fc407383551ef60e94379888907f60e846cb415f851a0904597806711f60dac1b2819d0e3102de0b9828d0caa07bc014817103fe05cc091828d17e63f440f480b70f5e1f2c33f8151090a19647bd927918e21d0c08a821b034e23d40af82a7199e172c1358768816f0a34091817303de07a45f9817106d60d9405b821b033a054463885990b42168c35f827918020574181835884f30a347e88743090a086c01481ff27220c2415281a7009a4734135c53d254a17aa0d3c3fb034d07a612082430902006400d85a10b4607a410d826b055a082647e836a83df00a40b881ff051a07bc1e582090d7623ea104c10f0226045c0b9802906d60d942c9817502da2084245922b188907be14681ef0f5e4ab43e5827883df048c0b98bf3021e044c08b806d005205c40ff828d06d60d940ce859309de4ab40ba882104d207bc8cd858d07ea3db20f7c67b18fd05c609181730f620a34014817103de3f4462f82090dba1c441e68bfd0b964c8417943cd9506295452f8989152e0c7c1088c7d10260dea104c28d0411069e8cd8f63152905c6091817317e61ec414681ef1fa20fec10486dd0e22172c179801102e2214418481a70d1e333a179c2451ef6168c5ec420997e61ec466b8b2f0486328c0a8874d034e4c7a0f7c17302461ec414683cb0dba1c4435d89b517b1069e3d8867f11f618dc31e8a2282e707bc01481ff02e600a409181ef09ee4f120b9c1a7051a048c7e883ff02e60bcc0f7802909c63f442869063247e05d494482d104122502179c7af079908260ff837706d218bc10d819f02ba1b1c0ea41a7851a048c0b981ef0052069c1fa90ef104207fc7b641a780fe01f4087811702e607bc0918a0707e6069a0ffc1ff15220cac4cb41ff865a0cc44c341a786ee143483186e702ea4a2468281f1034e25020b9c1ef0412144c22e820907de317c2a583a1073e2f7409181ef09863554014828d11ba20cc3178bf30482090c2f0801b02e6168c27086bd0926159c102821b06f6056441d883705de209c0ff82970c860bcc53d898524de29d2321ca5918fa2aca2b3c24101d2459408c81bd09f1152e22e828d0482090c008859910a1130e1fa851288bb07bc09183cb08ba00a446e892715062a7c5388825131112065f9824122ca00445c1445d851a0f2c3fd4409833212021e5c28d25590d5674d8f7f049e34b2104c1ef024600a446e90fd1ed907be01481230f62124433f84c30c36) (ReplayFast.packedGroup 6 0xa40aa83610666043c152830b22fa16443ec8f470ebe08a484d83f515423e42114c53d1b3208a44ed475f92aa14f4036845907ea0e7c8fd87971b3237bc3788a6f2396261a0f2c1e50eab00a43ec4567937a055a0f2c10f00fe044c2b381f3014e19342b381f306660b7408782a500fa045c089830b11ce16440f287550a6a1d7c84d83f51542502c8bc475f80da32a450847558aea1d7c0d9875516f1079622c845b07ea0e7c0f28aa10c3214ec8fd87ad0add159e05b85670a0e4fc22b3c117021e07c416e80b708de0a9403f807d02260c2c0368c99113a33e40d18a2908121eb4402940b0ace0fd48af8cbf8bd62842654cca907ea17aa654c52921723f7264cc45908b60fd40f2889d1451170653f85c0992b26f45444ab7a32e3a222e0c033259a2adc2e0900898ff147c20f8c7d88820fda4aac5a122210a9601487d9054a00a40aa807f00fa045c087811312aa0cf419f881505ba0d84a148f4692ab0a9403e807f005206640aa8117021e044c4aa833513e620547a3940d28512556152802906c20ccc243d36522210a9601480b70fb200a4148926b00fe01f408b810f0226121c1fa8955067a0cfc1528bfb8812443a4aac0290a0e1c145fd8a2312aa19225fdc36b19f238924aac3331446102493281f11cce1b02243c07f00fa045c087811317f60cf419f895507ee171c22189e5102a121a5fdcaa1113a20142049178955f00a4324495587ee171ca1f447b847611ea0c6ce0f1c6e25546b84143828a050c4bb40b7955e063463e8709016e2fa614791b905292abe0c68c7d07e60184087811700fe2abc19a8bfb02ea41540f8859103462fa25fdcaaf066a31fc5578335031a01fc08b810f022631f405b8ae100c23204384870305fa178c8ad81f108e2068c051860f17f64632640c029052131f605b818d07e635ec14a8aaf066a31f463fc2fd02a931f61f9818d154207945578335225a0daa62fc2fb02a92f2617d834b03e12abe0c68a3386664072446d0ad179102de0c680b7021e407419982fd2166063c13540b7831a0fcc14a83cf0f6202dc31e8637192a47ea05bc2950cf606341e783f3263e02dc88847ff955e0c048bd87f70ffe20643e780b91b7e0a6c6cf4301955e08b2132c26519190636180818d05220a5403f8117021e044c19e8ae100c20a2444e82fd03e2223422f8a29a19a1022446c2fd090f121c0f8486b8f663aea243c18f08110c06243818d05220a5403f8117021e044c19e83f315c20184185806d05fa0a040f881a310d60f04179909b060121ae7c584bf11be09a2243c18d052a0cfc19e8649054b06cc0c7c2ff1c4906360c68029051e197447d8061010200f419e8ae10dee063c637877b0ef219f422f85d1067e0b2437b85e30829063e19f82c90dee01840148081007a44bc63b833d07e62b841eb81ad090e3e2c7cb8e4f1e7e210c7f1418d80520a3c32e8061010200f4570818d02a219fc3d7818f051e0cf4185828118be13e46cc88f127c60a92180cd9910d5063e0c68029051e0184040803d067a2b84185806d031e0c2c14382fd0502319c6cc8f8b11e209a20c7c28f02ea0a1c1408c671b3223c49f18674831b00a4147865d18ee0cf41f98ae10cfa1f2c98f818d043a0da4446818f216a42140d48300911b0cf401487cb06d219f4147865d0dce2ae490782871466444a0c6c33d00521f2c98f833f0dee0a3c32e8061010200f48978a2f18ee0acc1f98ae107620f5c185806d06b622345149361216a11c47c5889d05fa319c0c64a2986b6223413d83c102ea21dc1438c67046e28a46388d6b0f6e43f451b86b388721aca638cc7116ad28a6514949298e30d3c9ef42379bae3b3c7288fcb1e2a08dc7f44c6f80520a3c1b4865d0cfe197433e863d0c6e1b8411d920e97872f242a18bc2890f00a4147865d11f60f040ba82870502121c6339272890f117c243946c95b311c48ad418fa8de4c7c2389360831b19f4994818f148207c400e8205031a373456c8fab1c5a3b820c6cbad13c606345d94c67839607040f84c5f913a43342ba465f88de511c32f892a989f071c0de81f08e2f45cc7e8412f825e1c5a5a2c4d5099a0fda3abc7570c91204e82a83f3251117ae2f58b450976204a626c6dd0e1d31267398e80879b0f344764c458eb2126a5faca9f0bde2a725c9c5c514d61d3432242ab97ea0aaa5c3cc4f0b4e348a297c52f0acd2bfe4eb8b9309d62e1a340ca5d0656260a155c9a706562bfa099c133025e1a0415544258c1e1092619c325063e261a60fc325063e0c3c4d74c1d8c9e232260bcea928d2361a602c7ad0e212fee00b856e97eb0c9418f89c48c1f183c7954beba90a109a5f4d0b1128d2f76244894697b31c2438586dd06ee205c520905512fd2f5e55a8c230e8d1f3625d87cc9783147c2474b8b8bfe312259bd0dd0b5910ce6de84331f1d1a6e701869a95fb3e6c59b8fcc90832d5c6548bb08ff31fe44208afc970f2d345c98b3f13ad2e0e896833496fb1d3c5504b798e8e36e25bac92119da0e925b2c6b508f52d8e6ff8ed527f63aa2137c46f08da49ac0f681fb04dd2d761bb86dd14d52b7e32487ad0eae1c3a1decadf07792abe01d8aae96a7462c8fd4b498f5a373a59cc37722852cde2178dd8863b12f418e4b359c36262a599c6dd1a09187628690630c3a4a22581cb031515)) (q (ReplayFast.packedGroup 6 0x311c1ef8aff05ba524a00ec0b7010e00a41488113202e3a9c036801d02460cd491582650476326c5ec847084cb1c2c38482650e060c2c9358c4707be4c7457f8e4105f61abc35a83bd99da11ea17dd4870c4e24441b542658b8a2d745ba868882470b7c00e411188be11642928ab4803b02dc80b811124560cd404380290522044c753830b00da0074132812300c20d9c89687250e4e1ca4249823b19260f4c17e8e4b128d048e93582fb077a4e6c84d82851b32048c0af43bd8dba44b486687250e52457c2499289197d0bee3d68fcf17ae1162132c0b702220cd4043810f04c9007608883350dba02dc04380290522045c087801d05f638941b3d1ab1b150bee3d686dd100a142c0ba928903e20a2429742378e5644b200ec0b7202e04449158335010e045c087811300520c2c03693650c920dac1358e1302ea0bec61688ad0a164bb429e801d06cd0446199901d046e02dc04381b3079a00a41488113202e3a9c93587ad05ba0ccc185895500be227424d8b53219a1ca455a84e3076a044211bc333203a0f341de82dd066602dc04380290522044c753926b0fb209ec93289550d8215bc20f8529046d0ef6199901d016e021c0148291061649ac3ec8087022600a4753806d12aa2444211909b1b320ef21e6c333079a1eb43a9849a879b0ccc05b80870052121a1deca7315290e6e2d38a7086cf2bfc1e6896b060313fc4d44171937a2d320aac3e51da104462f5845704d2210205bc111016e05c401481550ded079611d909682e3044437b829102221c2c3818709016e0fdc2e5829500fa33e44da8171066a11ec362417185be04420aac70b054a0fda088c15502220cfc0f281710f622fa20f2c0b702220cfc19a88e30dba055463b81710fd62ae427183f503ca0a3c935823b10ee18f462041e5867e0cd442d8ca50dba2ae433d87b1145e31dc185806d079e09e492b828f06ca08ec9078fff0c7a123c2b582690bd61702088c155016e0444180833d188e204c1fa81e510b60a3c9358c7706ce10a484d933911e10d9e19e8c47051e49ac2718a2f18ee0c2c1b38beb0a3e117c33a83bd1b310d9e19e8c47051e138c18584590cea0a046cc41e590b60444180833d0dce05c455c881302aa28bc33e80b7188e19ec1da87291482148438d861b07ea138c0f2826927be152c5af430182220554a5282948223055408882a580864472134c8210d6610ca0f2c67d0cf60cf463b863d03ca18dc4c88b3924d6017c14382fd047602046378c4118ce010c22b4111822202dc28683f6822305540b887b102220f3c5f4411182e21ec4088833302aa2fa498f91108223055408887ad17d2079631f829482230b2408841a38bea4804180411186660acc0aa81a305ba0a543d88269016e055414a87b10cd61bac5178c7707ae0c2c03683f7051e04445f484e30e0a49ac32e946d08ae2ae431e8a4103ca42146f6872d0bd606b488e85d3004e0a941b38a370736244a1b3ca751512340c4c742a5956e2d8a134c3f5073e35ec31b91fa83470554517833322fa31dc05b81710f62068c1fb870504d2319c143828e84d331e42b781e502a219fc2e886590829079655c925724c9068e1fa844d1af505c614a8155816e00a4087811700fa01fc0f28171067e0cd44718155052249ac0d1415580fa05c419f83350dba0a94089815507ea117c1348cf9219909a60b8810f066a099617e826a82ab00a4087811700fa01fc0f28171067e0cd43ec86dd04ca2014089810f022e01fc4f9807d06160d9c1348c5f02aa3d1c476816d0a7a11044b58bc1003909965e4826484d3044c087811700fe27cc03e83671e8e14f42b34265954208a61ac888911fd05c60f2807f00fa045c0878265067a05c40ba881303e2164447f417184ca0cf40f2807f00fa045c0878029016e0a449358171034708a4887417184ca143421482a503ca09940148f8b067a0b74159807f00fa045c087811301f601b443e835d036637b425f889d05fa281c86681f11fba068c13488ad0bde05c455e487d867a045c0878bfa8b832eb44f18b3f16ad09a67918ee31bce399404681b10b81099616e81e5054a01fc03e8117022600a405b8333052249ac13285070db621f49f8926103e602944aa842704d231fc7a344278db606cc3d68e0b040509a6550917884cb00a4148926b06660b7403f807d022e043c089842704d205547a385651cce0992213c22912aa07c4733842284d300a4148833300fe01f408b810f022609a41fa870d0e0a117c21381b32199109e5a783691a2e239c142920c84d300a4148833300fe01f408b810f04d21eb45be849a84d349ac1998b4f06d207c44738e670b2231f4926826592aa109a0b8c265262e05c425084a31cd105c678e8ddf02e23fca132cde51dc23c840b890008453068c17941e5854a01fc0878113005202dc0f2833f066a0a44114826504d2238e2838c4684d31b74089830b00da20141fa8e4b11c6426c23d8269050a3662132c6dd09c62012114c26b06ca099440a41e583ca0cf4152807f00fa045c0878113005202dc5fd81b30452276c50883f52136057c3ec8d9894533b446ec82771fd528468ae8fc902bd276e03e811308b62274866422989c6497a0f2c10f00fe01f408b8113005207940cc8229194e1f64053475f8c522dca114c07f03ca0b7403e8113022e) (q (ReplayFast.packedGroup 6 0x4cc15648eda03a49aa3cfc4a11f41196643b82688acf1e7c5b383310acd18c632c863091c7092c1288ee8915b1cb429d44779ae6378c23b8dc6913718fc5f44889842e3f9a392d0910e4921f6173836a90f34c7429d486b98d630ac2d648419e0e3c4478d48298aaa1bc2410c2731c1d02fe00a80be8b671bd42d98a08864727e44e483231351205600a91828ff3132c5204719a05241a2188caf50e32270c1888b268fd7441c67947a38e9e1f4a3c3c7b10d5e1ad4667867e8e93319c2ba4491892219fa393c0d501a600647d647259aee256a384d04106ce03d41e946c599562a4a360ccab1289196683083988c4f07ec40a409f813e07c22edcc890e9a176c67146158e560d8a2f2c61506d50b1e3d182c68b53138c02245a5861a26e21a7c34f09ea13cc4f5458f9eba34a41278e948b1b2b144e4833116e115ae3c6848c8acf1e7c4e344df988e137a100c01107a507f610081fc8a973f846ea843d1fb913b604c907a89af407411d81750e92323224dc01b0b1910ce2f88aca815b02b405980b1128502b651f80ad12cd0eae2e3844d07564c7c3c3430189ae35e2146cbf306e5090e11c828e808b01141808715051a0ba41214045851a10cc02281ff048635542008d2d1efe3d641f48bf4851b0c042198045051a159c0f74433808a10cc27687b11f1243ec3a381f70052126a276c433005201140ff849b9a5a1ee427682428867011414684331fa50ff628b86ec851b43f4022c04506021c54174828c86ab073406a4045808a0a346aa8401275e03447b6428d808a090e24d835480cf3b346ea82711e250116121865904863e2c121804500ce0a341fe85e50cf619f42e38c7307fe0f1c80e8cb920c50ff614090ef0b150a36180804507162fcc1fe90ef20c648fc3738c4704761974146867d247a32e455c84010a3a14ac86e428d80ce0ff487782810bc9019e5f985a5008a152c1c5804917e600a4180806721de08e44af8cb080cf0c04297804917e6090c0228029203a163c177806725c217841ae835b069a035462988dd089e470c55c85a9051a25ec414454b848615aa1fec243203a0ff2297c281051d0a362a58e0d04e62c12121c243008a3f4c36d86dd1605090e02287b106022fcc27887150d621ae49698ccf002243ec5bc4067848e43041218287189e388a022c0671f1601143138301213a2372033c04506020ba4022830121f6019c14a87d9051e03ac11c86b705a63e9c0f981eb02da14bc13f40678c4e011418086b721f6162c80e8b03064e0e2c9f8936503e6019c098889b052a0a344d9917e87fb0ff4639458b8502323a022c715060201146aa82cf0b15163600c81ab0fe10a860089432808b189c38a8bf30602237414a828f05120a1c11c858d022a1d0c02282ef05421b04024856a808b0b44022823520c632dc012458d8c4e1c5446e828f05120a541808bf30fb21634177830505460a7c44d8e2510d619243d9859b1a1e080a2c6c58d11b91b0646e8295051e08e418181151301002600483968d67364c7828e8080f700bc03d46ad93d218a44f646a78e2e0ffa340cbf302b1189e18084f10c4e19666aa856a8c4f0ba438a45f5a06a2d6a2e0c12f056116960e68159808a48840ac810d022a08d22c6c2d120c63e2a2c5cc731f160ff4831901c8ad7100463944dfa182137a2b3c4010e2a0b4ca4b83ff052a3f4480e910d1f4e4034238454b997638ca297c28d02311486356858b0d4d11ee492915a882b20f4461847a86031054115830108023554278cf711a56093c74b44ed9aaa1002273d097286d136e1d884c6850b0a149cc44d99dfa3dcc1398e96882b0c0491690fb1f121b74896828f1fa60a041438415052912fe60f84bf13460c4c4d044bf86560c6457944338db637ba20fca471211105662c830304d50c9e80e90c127e10c3e1c5897e86030c0418784f708423db2187c301083e0c9c639830e864f0c9c1808f6d186e089c219432786021054a3e89df064e269220ac30123590e2e82a901d09b2136c2f090c08603107c9148301071607bc1aa438b8602107c9148355071612fc1138414897f107c91483011d2d0e2e1808f6d060234ac1f58f708603107c914830109350c3e914849a86031fe420f83011f1243ec18782950f620e2c7e9430f861e0c9418f82950b4a26ba180d22909360c043fc449b9a12092c1268d5c8603126c278830089370c3c192831f1f1243ec4d7912d09ce0c7c192830f135e0a3c4e580eb02ea09aa23dc6290ce5107e38a841f235910ce21983eb07ce3a7c6aa8f5c886733fc6988d5507ca34a220fc715045510564d284f516110e2e3a386db07150f3e3d88294879b04bc15743bd98661a021c5caf909da310a1b3ca4708d90bee839801c852749ac149401d97e60072147cc81051d0a461c58c4905720b1477b42658dba0ef205bc0b71a25048e43c887a816f13ac5e1401d816e163400e86f70245063e29684928247007419f833d016e021c0148291022e043c08990171d4e0c2c09181b30a2631cc0c782dd04ca1b9c0ba8c4709ba07c468684710a5a124c2d390cd23190996036897f07be524c57f418f816e021c19f81b3031e0cf2091c01d067a02dc0438029022e043c09185df06ce09944bf817509ba07c43d9852e84cb02dc00e8512824702dc00e833f067a0c2c036851318e6) (ReplayFast.packedGroup 6 0x1ee44af45f58bea18b457a45218e82148445a904896c7166c2114b5f8ef64e4a5aecd211e860fa479840bb8eea02ea5a8c4e321fa22846f74a6d8c8e182c20f4a6594ca2974536926f13052c66729824f19e11a963528dd887b31d743a9863907b12ad69b285c7274e1cca352ced10d4a3faa51ccb5114722e7c90e8ba6951b2a3455a4af58c562dfa505ccab15211ab60148a0b00521ab2499c51708621bb2450c6db10090b064999365184103a607480ed0582228255cc50d2782144a53fc4cd1af129ee61383d48ebf1d7c5b74a378ade105c2ba4a338a522cea518cf731b5629fc74b46a58d4a3f3250fd47b20c502862cd80a0942f15542a98a168ed72d345cc8b970ed62e3a4a9c06b004923de476828e91c73c6c1398ed490d73dcc432cd5104a23faa3dec75d0f7920ae31591988f8b18a43e247cd9eb61f0c71747cba7be2d423e2d3df16a91ef65f98a6b0e251e3e2e486468f03238c41547138eba1d4c71282890cd11c365c28a990c562e5a361c5990d851c169ef8a888dc30a2488c46578f1e138203dc02f0f8a01ea15ac2b511ed17ce2cc823088672fd42f9843285e7149c17946218b7e1ef22edc7830ef22e4a29ac27104e63092273cbf323c9130e08c80eb051d11fe2dc87cc871b3b447f582731e2d0dee9db8a30831708640c542f593522c644328b00858f130c32b8b568383084410a893e8317085c6af409f962e14d200ec09f03161c2c20093590039062e0e0818b066a1f2c14a41c185f6062c0e08569066a027c200870d0e0a141c1fd92b3052a0a3c55c867b06ca4214397823b22b6139c57a41c18316027c200870d0e0a141c27183352566474c14a828f157219ec0e08365069a0d4c842835123fe12342f587dd163226a44a99285160107061b2836b03820d341a891ff03ca1c4a0c5c09f05f628cc1fd41018d06071204fc2950cf619f45f9809f0b8a040431a863f0e9a176c1ec850d287d040604f8bf30cfa0dca079cbf307b1027e33d8bf3013e454c19e409f85f6027a077ca371d51027e19f82dd01e6027c19e83770566100427183fb0a1a0f1c67284c9071a18f484b90af1fa20a1c1408c4f08020fec28684c9067a1b9c1e3886b085217ac67283c1035a138c185861b07ae115c310935f01de1b8450f82051a260bd4039837b107e1f5c41d87e50bd6334416391a50316078408e810108fe34521c6c33d06ee0c2c9af8fd1071a0a1c627438d8bd631c41c68cab09851a6e655895c871b17ac34d8a7b01620e3204fc2dd06d20b24079833d06ee10041fd82fd05fe178c04f469b9bd6337c1278d8c813f138c10e850d099217ac926809f0c7a1a6c84b409f81aa1e0404f82688c430f04871946c81e74d7c16e82c912460144310833d06ee10041fd850d078e33947e880f318cd188620083fb0c4215d250fc6f10dc32dcc50f8b6c8c430cf431e86370dc214342b785e321c6425a163c621058e2ac25acccab151103c6008801b01e10c5e18b89c69643128c7ab4b13a4f60d62237c3ef08dd25ee7b78f55093e3daa4aac6dd12a9040e24c8e0081bf037c081454196264db42a08b20871f1e9c1c744ad895a25ea278c4f116b2353c1268d0696b309441258ed08f6f3d9c3db824d15f9238e4718d61049a342a52dc3c314b52cee6a68ecf049e3f92595c37716550f161e28b3a8247138c09141298252514a599c333166509e63bc82788d4b09dc3524b53818a499a3a8c6090ea105be0b78bdc958f028c563410987060422455c01911552d3e10d913e967f0f5c6b64b2b8f5e48f2593c6dd1d452c6e1098bfe961f158c84a42798f0a09e2584c437224514fe29f90f6885710ac87a49019ef23da47c18f5b120236c2539c66701e229ca582c8a90a41268e5b0820f16dd0f161978b2a81e30f14078499783e607ec4d14621957a265c310894e96070a141014affa0263d824d2ce9722f63d524d0d0630a19255631383089297244c4d089a5095902be057894a830b32ac4c341838306061467848ff89260a1c2c8409f91fe027ca37479f92aa1e7a57ad46f08e11e3e3bd878e92bf257c69d4af397123d520cdc19b014d2a3654684bb09423932236c4711fa211b256cc11f1a412ad65468fd709523942546ce571fb6128c7f44a759cc6400c2548ff08dbf1b7c5dd40f181e211ca539c02501e245d2538ce371ca60fa46784a6f95b20fea150c7b3195906ee0dd82a088db11bc23680f51ef5287e83e89c9190a27d2508d3af14130f9c1f283eb1a6d0f9e7cd83e71a9d19a6334820281e303c47384a0780c611ca4fcc269192d276e7f68f9f07d2354a4dccea90872361a4d9c47301e251ba4d7cd1125f1071635185bf24d106ee0e281bb03e119a612e86688ea31d4434a94889347029c3264551a03a42cc59c453f8aa214fc5ac4981899215aa2a6ca1f161a153458d44758cee11d2489c9811226268a4d2c24f12bd268669d8981049e25ea256cffd1341125e24b84ac9347507c75a49a19f4a12847dc49819dd65074757497ba00e3ec42528ff692bf33f469c84a11a7d1e7e58d85411619125e24b895f096e1e7a4afc497151a3eba4aac5510a7e2c3a4a1c9d700e62592256d4ab095a3ed424c8ff8924b17bc33946578aa2195a489c4b7093e3b7a0aac1551d51244601a8d868f1f1e0c3c5878f07b123fe3058c028267)))) (q (q (ReplayFast.packedGroup 6 0x57c09c80e500522c944e888dd260606640f88c8d060614bc053817513961b3c0c889cd0e460dbc2b38651036d06462f787a106de105c20d90750ace18ac3288f431e2e0d0c45e40e580fe01f408781170226057c0148b2511ba4c0c196832b01ca25f40cc81f1191a14bc05384030322281420b841b20ea159c32881ff1d9226b40ed903c8323057c46e807f022e043c981807d065a0cac1858029164a08ac08981390322280410c86010b190396196815f065601fc03e810f022e0c2c98188dd00522c94115811302721ea41b791bf107e20dc41a80e5004a3234682866f0d921b9450291dd0e46229432889f108e2100c48340e58052057c592807f00fa043c08b8113027246fc41f8835106e082c0c9832d06560c2c98188dd0456064450087a906820dbc0d08a0511de058c0f3823505025104052826f133e03942b34235882e234483a41a1905a0dbc46e87232116366c14b82590342189c20185190b19068646e9303061607c418480a30d9211b445286510acd0646373906302ea341414b81f111de06440cc8a0512fa1c8c8df882f0689066e1b0822a827308ac46e930303360a7c1de8025046a16440d08138877b08ac46e829f00522c940d281ff0fb20d740538fff08060d6c20e83bd065a43fc506897d140a18a45e243bd93a2274c4b989cd0f420ef220ec32b06624a045c08b7b0f360ef6314854f1645066e0cd832b06622d020cdc9c1065a26fa0c6c6511e51057e185807d17e60a3c0af8265097e06cc4b4415f80fa044c01487d902be07dc8a6824726ca36620afc0290fb20a3c5f9830b022e043c03e807f11ca08ec01283bd02be06344948812831b01fc03e8117021e0c2c472802506ca41c420e86b90dba044c1ea818d10a21064455418d97e601fc089810f07ee1c1c30788aa82bf0c2c01487d9051e0ef41b282b300fe01f408b810f11ca009436e82f102261bac1eb871519461c4427183f50a0e1e5c2568913124606640cd85771782057c0e882ee82bf043c0898923035a022c0148225046616bc0af8429044a234c2548c3f031a10fc3af832b0e7e3c1c13a8dbc887f210413a840a831b393421f818c89531a847cf8f950e0a30fc254843e82bf14f401488d30afa224c45d91210bea057c5498a7d279a2a3a489c8f108be2cd46cc8c3f08123d1c66544ad804a044c08780290c364d64324839b082e306c4558447095a244c4d99121139126ce1958b6d20fa2dca489cd1306562db42a18b72895b244c12684ac877b01fc03e8117021e0c2c4728025051e08ec36e80290fb2044c5f981a50aee029c11487330ef2328c5c985870d7236641de496986161eb41328b79198e12fa494c17511de42c2469cf451f3a3fbc09288d284cb1b7460286af0d6a0992491ca371e7215d2350c6a11b4237740928dd291a73f649ac8eca825b1a0c096460788a6167e3b0859f26524c7c3039315102b171417387d283c307841ef467993664be21edc81510a10b9e3048e208587417c1618b0510950b5625e8bca85970b2c17c8ec4812b17146dd92d71d4a25a203dc5c70886191a002cf51000a3a4c03d824f1a4d01ee0028e9305f60934797400d8dba3012002c3db1e5e3d4404a90bb07b63cbc03d82e71ea219e47a985b1008200146d2800d1aaa08cc799859905aa211481c91dd0a5e09ec6288ef6800b00141ed8f2f022601ea04ac2511a4d001614a82b305ce389c0028e23017e0f6c797908d1aaa16642d7859d1e663d4486d8d2702fe0fa41238b3120c6441c7a44005812a10a402383db05ce361471386791ea60acc7978c6d035a074c0e38f4d12463cec2228f33007212e4469884f0fc200140bf8ac91a4d248e04a840303a619e46aa8454812b0f6c02386791ea63cbc6368cbd01a603546488f4d013602546278f3b086242342cc8247060e1af483a48c584f60a3a3c9c92308a61d9c557467987b63cbc9ac807b8cf2349a004c00900f519e61288f5087b70b6c8e98f510cf20b6c8398d2707d20f6a33ccf511ea60b846d2800d05b641cc69385b121e63ccc14788c504f6211481c8c510a5e3bda1edd0f31e650b5671382d5119612cc70f83db1e964bbc79b4425821e2f321dac44520990cbe71289288653109400f83b486470c8c197879306510cbe33c832f16012f5e6fc8e95094e3a625e1c33f1785137688d84dc979331cc9e24bc384562eee7c5850d1ed908061d383a90b3208025d3ca7f03e12416904890496cb4b3c904863294271ec411f40af815e2a92507c2711e01125e883849692e30cfc6268334926b07bc38242cd8b3a166416643738ec20dca081c9350966040a49aceab093a37ea041c04101051e7627f893483c72fcc5b241e1993628420eec029010d05ee0ee897080eb1e74852817b00e9077650984f5176e283a0bdc1e103ba078c0bd467f87620fb211fc711047e19fa23ac32f08e92e7e2f880791a9d22463d391a71309221e4438890954f182ca50438f80522aac4c5838f154d2e660e7815896eb1b1c5c24b6784ee3a5a581d257160526ae77e8dab011a28c2130c5ff04c1042611181088d4300d435091fc8b1338b473a85891afd221e44390a28b4b16944d546558432195257ac6db186112667bb8f5b1ef212647be4a07810e01124afc5911a4922d634f913723f102f615e80bc84934bd450382488c5b) (ReplayFast.packedGroup 6 0x3f342168f9b086210bc7e6842925ce012465a8fed006e3f7c4d8947920ba416c1f7859b0236394c0e7928f0252049c20e411b82b2353c7de8057005a087c1c2824b1ee210fc3fb903909da3c5c04982610f6a0d0408d811f1e860be41584159844a056221fc225111641144ac415989da256201bc4e308624b9c7f6842f044a10a48f0905b0b3205647298037087e353c1ff818100d613c41238d6705e22f8a21fc4310852478403e8cbc82b3073c65a815888633f342188fe4885f3f342168f9b08520ebc7684137826e0be434c8d48883b3194996441b88521ab4014927e83cf079c6ec441997e62e621bac375239d0c060f58300882f01f420043f980fa0fe21dfc06329050ef603e81e884f31e2413c40e780fa039a1d1ca470e110dde1bb88fe873b1fe48c1438f8b7618c21c5c21b1c290c060fd830083eb07d432f437b8196180ca238ae108bd0dbe00b940a868b01cc92492768687132453d432f80fa0212196c2ab20ea44e432142eb941e3a7a154c17b142e156c55f42a38b8e184212dc25b27be2572150c29f19b9096e03989fb04b6272214fcd1904e2341a137cab10c522efa132c8e31fdd0966016803719e1095612a8ed10b6a3aa212ac5b70b863e6a124c91914e908d62db903b116217c483641a7887616ec0d342299536411a105c03d2859079e21a8fcc83b7097412441b78f923ba20d0ccdd1a6e10bc6a3419d8e3a150c0c441998b8a01ac2f183d3099e0f4497b870714d616b434592070cce3f420cbc19715fe3e0a0cbc1971ef212947ad4197a02612847ab4191a5ca00720c3cea702c72fcc2bc415f897204ce01c814f21c20e72081c1031d5904962e3840081cb336418440a7805229b203ec2fb00f901ee305807a80ff04bc1818c2f004901f609280e5178601fc0878117255e03944f990bb024a044c03e8cf9014e00a430b813320c6162c123901d0b32168c2f086c3032234040af8591255e044c08b810f00fa01fc0128493082e23bc4288b4482bf01b4270838b02c6138c1fa8cf3030d04ce9578117021e01f403f812f004a057c12385a30265057e08b81750342204a072d2af022e043c03e807f051e057c1ae836114a2065c0cc819d025e00940db817501ca204a0dbc2470b4617020cec2ef20c61d3c6224199859e418c8a64197824a029c5dd415f80fe01f4092828f04f614bc1598113022e33e495780a7021e00a407d83d7081207c40af858705a60bac99a83a3048e0bc4646817502da022c98e81970b960a820cbcd0123363acc3ff8e9517ae16220afc117021e4abc03f807d024a10240f8828f0a5e029c089806d02be4d6411985cf059e30fc8a6919b0b321674831862702da35e43f58a5314e6117c1df861d26c1061e55e898f282a2a220afc117021e4abc03f807d024a10240f8828f0a5e0acc08980a702be091c2bb8c8d02ea0bbc0458a51035a03ec7c5850d1b5e3dfc74d8eff0b6e30d20afc117021e4abc03f807d024a10240f881630a5e029c089806d00524d94680862f21fa06745888184824b0a3c0c3815f00fe01f40898117255e029c08780fb07ae0a0409292d326b208bc6aa82cf187e453438a8ca322722ccc8cd90631f4e25544728a7f0452022c3f58369035a15ec3f18f54824b043c9578113024a057c0538281005216640c38a5b0322178c07d8197287e10a44d54197821e4abc0898125014e0a040148599030e296c0c8815f01f60fd48cd89aa832317842d0871326c9049614081170226061c0af807f00fa1bac67c92af014e043c01480fb07ae091c17886dd11ca09940128409011622ac0f8857702ea35e40c8859b0332192416b832f0852111c651827f035a26944388197024a25ec3f141259b3a04946d641999a022994a4b83f52315064604580fb0b5a182c20c8851233628c20c3c07f00fa044c08b8cf9255e029c08780290b46169c2ce91dd048e324c14088e5055210241cd817919aa22ac2bb8d010e660d943588b270e2a2d7c17783f5178204ec8cd845f071d057e1478281022e0acc03e8cf9255e043c03f818716f2057c3d685a318ae091a0c3c07f021e045c15990bb255e328c3a789f306ca0d3415a415f96f21eb42048c590aee04ca09ccc17049a347a053c15f03fe01fc03e811702be08ac46e930306160a3c05388130dce418c0ba8d0501cb0a8c47788fe814f057c07280a706622ddc053816702be04e4940806d030e163209cc15f11ba04e42b380a70662039403f807d021e045c981819903e205d45bb822b00522c9410984eb041e18a41b08b808273029c19880e500fe01f408781170226057c09c8cf900522c9498184730c2e11b41d894410bc62ddc0b381ff0322066465791c520ea084c2758b1b0eea131a0c8c1ff08060cc40148b252502081c3d384eb214241d480d837b16f6221c2c040a781ca01fc03e810f022e044c0af8139068233e41158029164a237498189d10f4217bc0538973051e07fc3ec8191281211cc4e583f309d242847918de720ea0da451682752009064601487d902be07fc59280e513a2044c03681910acd06864778940832317bc4c28dd91e2e2304138880304a9029e08b811302be08ac03e807f03322374087930303e214bc1838c8d00522c9407289d10bde33e40ff80a708e62d4c57090751a3e288c32440a780fe01f408781170226)) (q (ReplayFast.packedGroup 6 0x2a2407583bd16ae18ac03e89c90426086c2839409008a2d8419a865102ea3c0c06c819f0a7d04f60148b6f0f4e27245a68a21112a200c2f88079064a089c12b40e184962dc44e48adb094203ac0148b6f04262a240ce8b610ca2083c8d98c110c5222544498b7310fe1fa489c8b2d01c217c45a640e1939205941b8802916de084c107862916e619448f38b570a6a2db430f86250f4e245c48a8427077a2dac5158add15a641fc0b4819520a60ee41db847d0fe606d4070813d0f7d06764e48213094200a45b7819d039e2d5c8f3862b23661dd444b88c322722cb40b283ed28122dac26dc4db24d50fb69238b4c839f199c0148b6f1392511c1d881cf07da2d320e7c667288e0ec429a8b6d00522dbc3d384a101d650241de8b6b14562d1c44a913910fe2b4c596419d8cce03ac0148b6f139206740e783bd288e19fc5a641cf833a086c0148b6f16e618a44e4821316ae0b1c86a81cf11262d34431807d121242fc20191f0833b00a45b78b730c5227241098a2b0abe06745ab8c1516d91286075802916de27240ab821309fe2d34a04842716c22dcc32884a1077a28ac2ad8a890c523c0a250c02916de19445b989c9042638f45ab424b8dd627240148adb16de092c5a685ed0a062d344e4858d00f2144c7bf82fb1ab9092e37584a116d616344e4802916de1e842f787ed076249ac0148b6f16c21bac12544a18dd600a45b7940916c2092e4e4901f04950aee30a8768849312841248d591cad0a9e76c81b11c01001667082a71cae0ae400242a78576385a145cb390cbe17741458ced054e1cca250c24914ea395c2508e588d431d8c14641398272466a148cbf30521088e5f9822280ff2fcc03f43db97e60f6a212cbf30849181e5f9860686e72fcc1b9459f97e6167a34ccbf310290ca65f983288d272fcc58143d997e60f62347cbf312bd1a365f98a7e8d132fcc370466f97e628b2334cbf30e4d06ee5f981ba8cbf2fcc334463197e62602317cbf30e910e765f9839c8c5b2fcc3d1456b97e615aa0e4cbf30391189e5f98c7a86032fcc18043cd97e60f3224dcbf3093504be5f9812e8c432fcc633442797e6109a1c5cbf30715176e5f985da8c3b2fcc627461197e62b7a307cbf30c1d18065f98b788bab2fcc3ab45cf97e638922e0cbf314450e965f983a48b5f2fcc473415d97e605722d5cbf3219916865f991128b272fcc369459197e62d3a2c5cbf31b7116265f98ea48b032fcc6b2457d97e645922bdcbf3192515e65f98cc28aef2fcc3f8456797e6339a2a2cbf3195d150e5f98c648a832fcc344414997e6052229acbf3161d038e5f980e28a432fcc535451997e62902284cbf30eb513be5f989fc89db2fcc4f9409d97e60272274cbf30fe9131e5f9879487d72fcc3c843e197e61e3214fcbf30d25080e5f9859083e32fcc277419997e6329a06ccbf303e102b60568b4d11e602b45a689d70656021c54c896503320a3c1408a0726be461c14f91b6815b066404380d9051e0a0405693c90fce0a8449a4199810e036414782810cf6250c05691d727921f9c47d819901b2250c05691d7088614741f583e0815b19f404380ad17fa05c631d863506a1036614782870a7a19f433d808701b2275c5a6832b02e103665f992c517fa284459f897f0bc6133c22380d908ca080a1a8cbdb0aa1096e0f2833c833324d412d82a0815b2fcc33e867b010e28445fe84e312fe21a42f184cf09a2080c53580ad0a260664807830b215e518c80e8b2723a60d94397924d0b26425c0e187dd0a8225aa056cbf30cfa021c5088bfd12fe133c535867b040634342f1886906d20d441b5872f241e425c6b1945b1fa203544768b27098e276c1b4872f249a425c5d788fd147e2ed4056921c898f10a4043915519a6481404380ad04e218b225bcbf3174d10ae21585450aaa156c5e743f189720fc225acfd11ef6511a0c1c183275903e65f9930f01f227ca0a5c783182502ee0a585ed01750ade5f98fd3102a1af20a1c2bf25a20ad209fc1ad027e278c0a189a6827f04fc0a08b0c82bf047c15b815e89632fcc264868c812b2fcc04a44a9896212cc72b442f888a50b2216c27326610fc625b8e56878b01f41f8801c816725d44ea80b313110e0601985bd16c902be03e9390815b02b4057817a868f0fa47f54317878a0c5c4f8411b8882046a17bc5bb04ea24149984299823e051a111c5c518d2333c3e9419380be4eac03e912e8267141c1ff40bd8f6246e202ac96300ee01e449e401f8992007a015c5b90d0a00ac21782d527f61cf439d8845109e1f8402a4091897a1a1408f843b085a23ac14c8133108a212c40c88a9178e02f495b816523ea1b44418882705ed007e5e0801f2885015642181f9040e206405e8193178e1a1408f8223097a00e41c09083096a0d1c2ff889f00aa12a42ea891e80ab015404887b4896b20c44138508895b16e429044a98fde236c89244a393ee27bc43089c88493092448c84bb09463fd221fc87b096a048c25c90028863010403092f1010301f4040442f8c421a8a216c5b90d5645ac475441d808e37a2148c4ef244d098672a88211bfd096612c8dff0056341a125c2131121087e1098629041d079e14885350d66322c13a8d90839f17c44154159a24e2012094c44f1979049e34787650b55046e4cc8851002600545c3403783ce) (q (ReplayFast.packedGroup 6 0x9ec4bf8715099205862f5801682070c2c03e93a9007e384c0219017088e147450f8023091e0f7c0fe8f971faa393c2538de0820303c403e80a1275200fc70980430226117c03e93a90086010401f9017021e044c2978621051e05d413d801712fe142c247885907be040c720891d09890286078821b0202038403e91050be2044c6ec88dd097e07dc0b08feb145209d40bc829101423c5a0b0c0290616121c0acd0930afd040607080f100fa44142f884bf00520404a178fea820f178453b408f811a023c78740238aca008a078c0f10436130a080c0e103ee18ac32140f18616011406080c70196043410d8cef039a074c30e8577191a19340bb8b3d0b2215f410185990bba23b404f908d097e2374177836106b6437c57840e18052273c014832b062626ea06dc505091902ee0a89078816f09ec00b4023943e142a00bc0bb02c2008c0d68017016e20fc44c80e104321ea403e8c630b0a27ec08084e30a0201145ea83ff07920f1c0b782468047005c0b080e102d202ec011828e816f1ea48cf837f13f5008e07580db004603c4a04810121224f7c05b8557182a42e2080c9fb111a2eda078d091031a291424081a91755036e014862b01b5008e07582190052193c33380231e523b2406dc62920ca0ef4527402384de3ca200bc1070f5a02ec0b480e102c2086403e8023002e1b6c70581b50bb2186c31580f102cd005e00b816902c218ac0b3861b01760384083802300fa036c65589bd09c614f40ca815881e31e143c587ad02d202ec06d89bd13b2198429e836e802f02ec0b080e10432041c01182070f5a1bac39c807d07ae23240e7864f01da242423983c301e215ac12581670822005c2bd8641073e35447ec8fef1f3a00bc080424b885214a44de40f181e21eb43948600840f041c05d816901c2058410c807d043606a40b3862b036a008c46481cf0c9e03b485f80f108e6509c1e1859080470c2c18f86bf0656008c4d441cf84321ea49e388c9107e194444c8bb910aa27ba0dac7ad0a0e1b6c70580450bb20c2c60e41a9843601f406584c282cf041c05d80e100fa2b944f1832b1956138c85c81951141041e05d816901c2058403e858d230e041c10d84c3019606a42f7883d118624940b386768353461c41e88c3176618ac4d68cab11c2193c7c586171779041e05d858d005205a40708161230e20f4461883b11ae1ce403e81070bde06a40da84e3008a0cf46668501094506d605d81610b1a461c08385ef0ced06a62f7858d04321ea49e8850d0df61bf402287750d9e1b2c366833f0ce224bc49882b30c4a187c8b74107835202ec2c680e1149a23445d981071f1632aa083c07d195626f4271840708020ffc39483a1079247a408341a98a7a02ec2c689bc833b080c249416180522bb407580bb13ee0cac070807d1956138c5e889ff0db606740b08bd2833b00a4843876d17620ef4525416f86660daa0b0c1951009041e01284891851038601480bb020e27dc0708b96820f02ec10c8169020e0c2c18f86bf158a0cac4d489d70be2008c4fd841523a9008e36e88f30045041e0b480bb278e20fc41e88c302c226744eb819d0cce26f4923853d0c3618ac4f18c1512120dec4fa8403020e25e20b0c02901764f1c41e88c302d206a457181610ed62e3c655865109c607f451d86db1736117440282fb032905869e38839117620fc44c8667036a2e6c0e78b8521aa42dc655853d0ab22e542718c7303fa28d40cf816f2352058436d87ad0a31073e41a86671212100c60a8b95288e25fc47686e7040e173c0e742078de2428c63982371685073e60a853d06f638720dacfa324da2e1460a8b94835302ec9e3883f11321e720cec9d712ae27ba0b4c0bb14ae06740b4802915761ea44c7919f107e2264108832b01d606d40d48abe836b2d44655416980522aec3d4898f233e20fc44c8211065603ac0b48abf033a06a67d18aa5077a0aa44de419d80522aec3d4898f233e20fc44c819c82d300a455d87a9131e467c41f889902d206763ce8a9882d31a7403e81690d5e1ad4676862d032b1abc35a8ced008a2df42c44169931e08440148abb157a43f437d41678c560d3a09ec13d136e0c344d4416599ee15ea09ec321062a2bda06dc13d01b62b8a09ec99d0176038627f93de81b700a4576899d017601f406d830b06420c545688ad50dba44e466c830915de254414b862915ae11e40c68a1b0c062b9a06dc07d017600a457687a9133a08441be883b107e1f9444c80db15d2059c27583890de204ec29e877f14363f145a382ed15de2bac29a8ad081b702ec0148aed0f522674108837d107a230c41f886d113201f42838133082e0fe41d883c907422b9c3288467147626f423180db15de14f420183bd1c1640cc50d885315d502ee0708adb027a2a245b8832301d600a45b789c902ca407c10980bb169a0ef45ab862b02d250244d14165864628741b58363139228ac103802916de2dc43d0901f21d6156456e8b57035231844488b60827b2c04544813d145628741b5836300522dbc3d3872b0f5a27244418b6d02ca176489686db165a055c664416583521cac3d6802916de193c33286610ffa005c5ab85631f9e49343aa8641162504f654480eb160204f41de8b5702ca05a60148b6f0c5627241098b6b02ae059c58d89a30eea136a0b2c02916de) (ReplayFast.packedGroup 6 0x25c81988810d2a12da032cfcb12060662027c7dd237a0afa007c15d038e189a005c3ef23ae0fbc032800b001e3fec02792351aad013e027824f1db9003e1f7800e80cb0fbc264820080170fbc027800f074e16641d4801107a61324765945d07de013c8f0800f219611841d38599075200441e984c91fb6133c7e0933b1ba605547e3806508d208d46e98309151a002c7eb42358b5618ba0aac2770c4610d40aa885f170a200411a8c751cb9002e7268ecb00163f6a184cfd7087a374a005c27700150c165c1833e85eb25bc52142ed809210ba163c49b048d0b166238326856f35c471b843b1ca90ad60e990da855f1d743a9858b02ae0c1414485ce852f18fc2a041d98eaa31dc66d416d85d21f1a0a1c67b0cfa1a8204cc349110a02648c485a702860abc0ec83cd002a05b42a19066852713cc45a4283a6524962137c703036a1abc35a8cec84cf1a1415e93fa81d314bc13f40e3888a012404d806b0bc6314c06980e3022a03a42a24257a0c6456a125c7b917d908fe00684be8337066c185809d001a0d8425f41bf837e031c0608c8d0a8508762a989e28433086410e423d8a560ca2111ca2727e62edc4bb421d8cb61ec4a1c9225051e03dc1e182b70f061b742c54219805250e400e828f01ee11c41e183790545082e290864a840f374428441e1945e021c283931c83bf097467a41bb867e0cd436e82fd0b9e09aa02dc05b00ba06ea047c0fb011e02e20d5d3df151d02fe30e80bf043a03641f58353242a06aa0ebc239166507462158780839307246f441cf86ca052c62c4031899200c20e5c5bf2101055e12e824482870a0c133413d82460a3a071c10d071502763b186af0d6a073c04e40cd90ba005498e409d836a1b6c3d6874f0e8e1adc06681d10eca0d7c35a8739035a121409e9351038606e4909930f0ad202746f680e31b322c5c6f784291baa3f8476683811e25027636d84ef1ba207ec30c82830139038e0dc81c30db6050c23580e30b25050ea238292827b0d7c35b87ad0e9e1d1c9688589019a07443b281ad028604f46ea854b1fbe3cfc7b68fdd1c9e3f849ef85b102be072c52e8f9715f643cc766413d82861d943a785890f5a1adc0da86db0e8e055c0eb8af91cb604f20ebcf6f1c5612bc4d4818105e9050e06681d10eca1d3c2c487ad0d6e06d4242835f0e8e4b4436d814303be3dbc15a8e2b1ee6175c95881d7095e117c508870c83bf055c190813d09ca16920ebc5d7256210020a1c76506be050c2eb92b108be237c2008a110622325a066c1d10e9e1abc35a828f19da16240668295022601120e8c74f0d5e1ad457881cf99da0a3a0e5d3df1651070611d8334836b1d643a785d88333298c53041958aee091a091c689067902c6091887b087e0fc4731401f89c61c5463940058c1600a40ca932905460074002820b003e02c438a83f703320f0451784971f161aec7b68bb30662278a0ccc60b0052108c63b8004816300143058029016231dc21140b1800a0fcc98f92250161007e2ba8005003e0fcc0e5860b12564c7c0f8802918ee21dc058d26b0489007e232860b125600a400282a307ee15d40e58c77145e158443b846b0782188418385ae800b00a4151801d0c16192c2e4931f2652065433d83fb080201ac33e819902d206d429e801f039e158438d852521ba0d342b981d106b60014191892d084224e40588476800b00a40028cf316022c7c0e08404839f133c80c86e908d60c1c31741b58546182c32585c90802138c59d93df058d066615183fb080202b49de8936832b1714a2f4177841a1c948488b5512b6318c444889303be48c20b7ca3d03ae2e6a066c787015b03340b780ad0d5e18d43a68222815b05bc06685c5005202b47e990fb18d23e2436b86d90db6182c31b80d5266605dc24a819525ca0664a1383a320d610020ccd36103c207f49ce419582de02b47e986db0dae00a463486372666033487d860b01aa05dc24a880c82ef067c43c40ad8f6203343808521032a171432590971322216c11d80cd0f621c0429092e50b8a192c0ca909702de178c5fe83fb132208f499f8607230a00a488280ad02ee1e042c784b91cc238c41278cea832b0334380868b0ac105be066816f0f621c0c290870b0b8a1abc66783a482df2e8c066d2e50cf61ec40b7823f0c6e18f46e885610c7e0a3c14380cd1c0633d40c6c61d06d103361478287005218dc31e8dd10ac21ec48fd801d0c7e168c11e80cd171a18fc5d0828f050e00a400e8453019a087425b85eb0159033606680c5038e066428541778d0203140a9416f8cf61ec40148c910c0252540b78029051e0a1c06a8cf50c3905be0148c910cf61ec40b4cca30c01058e3b08af10da9002e0d88c75058a002a0aac62310be20042dc82772055040e29184b6820300d42dd934e81e342e458e834e814303c403e8ea7202e044c10d80290616028408093591022040c3db860b202a058ca068648820700a4196864882030284078807d022600a407d81ad06164ea4020804302720aac91b82b306b60c2c09c8101049a17c40aa93df16b504063528ded02050286078807d014203440148b250be204020b3c27b02c1040e12a8dd91e2e317476841018a2631cc7ef40a1820203c4185807d01424ea401f8e13008600447538113005233e4081845728da182c25a944705ae))))) (q (q (q (ReplayFast.packedGroup 6 0x39720e0d375097252b20dbce53036e45ec7cd41b79b6a04840db8dc31b46170c5988319106506de1388f27121e3c220b1d46d24d626420afcf5d1b660bac8bd412782124aec42d8d1d024d053e084885b1a3a4aec09381630212017c0408027002a216c68e81930082171495d860b0c960f2c32284290ac219ac014867d0d16021c00e80f1052e174c16982b302be36047578dfb1d0a06c408f81b7029e1f6c40c886f073a3aac3439341053a14541a08736836f1464884415f87ae16d41ca83990dd621149718819221206dc0af8d691b1235f446c8d7e836f381474e8e8d11b23b620afc15f180e0a9c0d8831b053637da0afc3d702be3a0c0f38df682bf0f5c0af8e2b1c020c6c14d415f82be08d20b1c10910b634740c980410b8a4aec6c781b71dd23ac470384390972049c305864b0c8a00a404383d7052e0b4c15988a31d1d049e22b81c08213017c040801319b6009c42d8d1d032601042e292bb0ec2167c2a08429088e0acc0b1866b005219f431b8087003a0dcc83883d707e61bac0f085d303e208746c78ebd1cfa3ac47038ec71db6023430284a7024e0424747421da5761714020819310b6017c04080270026336c3b0859f085215041598d1d02c619ac0148087003a19f41b9863707ae1bac0f090710ba607c41ca8ea883e3068c7cd917b0b86316c6da8845024e20640f88db31aea23646d141f18b860bac1388e1111b23bd20b1c7610736176c0b141a3849a0e542db8871034503de42d807d18ee4aec2e2842904d2182c43b8aa701ee192a0f3c3310e7d07062e2931f0c961a6499b41b989aa44f49fc40f1936a50f206cc0d9138a03c493e909081e303644f6821d01e2271405089bc82bb07c404040f181e203644f689e9127a262c8d089e281b303644ea89c501e227a44f186c7114e453c0cd822281b305744f580f113d2271406c8223237e20fc44c899b13c504fe111815b027d05760ae80d986c203620aec22313c6155407889e913162c1c49e822301b2278c21389c52172453a06cc0f1138a0a5414782ab01b243b440e91d32176057419f83350f5a313427180eb138a046410d86f10a7a0aea0aec8f30089036607889e9138a1ea4155900b1072203c4d3898b044e036405494030c363a5c1478295067e0cd43d6826f0dba0a240e085ab19ea057415840d985560a3c4d3898b044e3a5c19f83350f5a03643a9868881b3269c4c5822705563a5c193828f067e09bc07889e9138a1ea4805883f11320364423853d0caa435206cc33f066a1b743d6828f052a03ac0e085ab19ea0be415881e7043606e406c432781e21f6210acf7b0a720912078c21506160c9c4e289e301e20ca48bb89ec86530cb410ac9c50f5600a449e9187107e226410a929481ef1ebc147835101ed08561a784e3138a461c41f889921720c9c4e287ab005224f410a832f0652160a197c6db294a1ec470589210d6a333c2ec4329843a27b2193c32913aa2714193830b0d8e32aa194c029010e275450884e327be2712193c3af09e202160218084827f04fc71542e78bc63f4480e82e70d110c8e2c0813c8643324444e431fa70a01320f1c1e31809055e3a787590b161a240ab43138b1a3e9c5454311862200ec0198dbc86232444754430d80d608fa184c7ad2126176215fc45708b21d9c2b742b185760daa11fc3d10a0e0f5211ace830bd23a720b6c5c90bb605b43b192d715e100ae15e802a84172a3c014894484032aac014894883ab1e943d08a8e83873f44597847283230f141fb40f9888a1e62042c05f0101012e02582db2579020604080848083010488f805f065d006e008801b26fe2fe2026c1d5003a064402682a305ba056c2b482952362070c276828701f106460ea801d032201342e382a307de08d410088af078e082ca5286db274e0e6c4cb84dc8417082c33e87b28417007402685c70416148437382dd0671082e32285ad0cf60f8416e86de8403075400e8201046a0fbc2e3820b0c6e19f48fd9036846b0b942a0420b83aa00741f782a30736442c38b420183aa4e0c00e41918322075655781a917cd074e33d8b2a839b143403e83ef1f2609ec00b8ab919e5029e03e80a707824f0a0cfc07b07f5066632486dd0baa00320aac7cd0f862c820a9c1b903860362099c15303a9036e11f822a812f0304646861c80cb19f4105404f80ca012442e81cd001e074c04b804f01820a3c13d864d01b6035e5468016809f035c55491e10092019400781fb038e0ebc42e800b25b6013c2ce868d15520554334813306790556944848281af0ebc0328049039a071c00781fb25b651e442e859d009e0d6c177812f05620c0c17740b79ca23dbc7eb8d4d1fca16cc7f44065875e019204fc5d9069a131a032c0d5022602dc04b8a32809f035c0e680d7012e4b6c2cd90990b3a4b9405b91e1009206f40e3800f03f612dc237800f21322a3404f81352666013c3cf8064826b231400b40d7a5b6167405b80970092035c0ad8cef01aa455c2a18a8d009e153459d40d7a5b6167406d8493099a4cb409a8542816f025c9c4409f994202dc6004097812e074c06a8049012e32cc04b804922ae0454086905d096e15dc012809b0e61025e04b800b25b64b942ce809f05da47440a88294813f067c0868115018212dc61c8a59013d025e02480d501ae4dfc629810d022a) (ReplayFast.packedGroup 6 0x10406b40ed91e20bcc84d40d7816e2ff417d81130272035c5fe82fb015e044c04a80b71ec60f7c0768423208e4e6c3098d9915e2064c08440ed81b241dc5fe82fb016e3d8c08980fb049a0c9435240e78e0e1a4a06bcbfd07ae3a9a05bcbfd00460f7a057cbfd014f3474a23409587ae144c1ef401d8062007203dc5c91b76332a026d12103122da41078b7e8063029c0148095006236ec2e3804d088e114c03d85650e6a0da203dc1a9057d013601480a7006236ec2e387830f0a01f40268045015e4cd404a8ab9289a01ec06b80b680f7025405380310e6a06a41b4403180fa013402280af0052029c1cd80950062171c1fd807b01ce03b422580c9238e0f2481940ed80fa3e1c55c853681cf01ec03e80950062171c1fd804d008a029c01480af266a0e6ca1580b70a1a0f0406bd3a101ce086c147866d02cd01ee03e80950062171c0268045014e02bc22384531f0e2ae429d80d6806301f40268045015e00a4053839b26ca1914305807b01da01f41fd810b0062471a085c09500fa114c7c38ab9115903b603e809500f60fec01480a725ae19143058909009a0114057933507364d941a180b701af06a42b740b780fa115c06581c7002e09ec3fd407b8052029c03e804d008a02bc9b28095089a11441f7807b1aaa01f47c380450a1a287c3c0842b04360652057c07d009a029c04a80af089a01ec6aa81a903a102be026807d008a141c1fd80b700fa02541fd80a703520dac1b480d7015e254480e40d7814e02540d4807d009a0114283875506d20b8c21591850f0102de04a844708f5029e05387ad012a18e4320804d0052424c5a481650bb6276414740a7814e06a404a40a7809a01f4022807d0052143405380ed0782067c8e040a78a1a042c27193b5012a186c05b80d70ea61d8c026850d012a18e403e875500521e2c0d988f502b607341fd8451015e3e1c27080a706b1042e3a9875d012a18e4320804d00521b9c83185c10b9e198c1b1834b051502de0148317041e042a053c09500fa2ae403d8940812b02540148c08812b013403e8045005219240268767181a01f404a87ad201e328c053860b238e02dc09a85290f0104d60148649181a029c026809519461d9c3d6900f0c16456403e819b026a065c97293830dc502de0148649181a029c026809519461d9c3d6900f0c1645648e3807d26a602dc1b090e90dc502de29480b6814f01340148649012a1eb4006900f263601f40b285c707f623dc8ad40958052303428680a70052192404a804d05661d9c286873900fa0d843a985c10dce132c46e89af0a6614a43c09185075e240204ac1350052192402687670a1a4c6c3de822b0dce132c123819700224bca026c04d0ea61d7409e802903c2303402681dd0b8206cc0ec8c9d0ece1d4c03e80950b021b6c09286470c164564124813483c301340ee85c103661d4c17f83090679077602687530eba0cd4344828e83b3013403e8095005206a41b0875d0ea60cfc19a89710b02090c71a91ab227501360148649035200a41cd807d012a07640ee804d03c24b941fd8fd1022a407413d837702c107860ee81d9005201f43aa8f87051e09ec0f08029009a0e6c04a807d0b8e04941fd942b02c107866dd917883bb07642b7407b8052171c972807b089a3e1c16041d98eaa499204ac76300520b7c04a41c78d0217aa0d5c02909f9054e0a98ac3132a13ac0d54153932a054c4a681c71596084c72488970faa0cc41a24153838e054c50c8a8f014232aa0e3c1c7153a13fc5db8a8e838f2aec0e387ad159a49bc54741c79576141c36d8153162a1c3c185809d159a154c9fe415382f6054c5478a69157613d4414914906160c54540923f14f1054e0bd8abb17ca2a3a069ced31b0e39e47678ed518a240a499240c582a6056a05dc3f700460fea044c09d0175013e02783fa801f00a402380c501a6026c64890ed05b6071c04481d9211a0a3c2cc824718ee01140ee8175001d0776537851083b303141d741c78f6202b424841b984863412062c089038e011c0148d85018a42341478599019f0a1c2bb85448113011c01480cf011206e46658779230a2fa20dcc02901aa1ebc44d41b79612165481f41a788760bda0d1c5bd0859052e3bc814a82bf00d40af4131826206e20ccc5cb0dfd009e0fd802682d31a44180406980d2135a0afc275034d053e25e82c281af19041ec405f84ea2e2a013c1eb0d19008e011815f0046035c01393590cfa19ec1fa83d705f6017c42d81d902d206640ff858d024e03bc25e814e833338ac7ba8e9721ce2bca06bc02300fa0a52011c1dd052a0bec9ac802700be064c67c819901ae1d9c58593651a1a44440118acf06d5035e0cc82952752010c089805f19f2064c753828f04f60bec01384570a26328c06b81a30612121a0d1c2fb004e328c0c987550476003497794472742384c27c419985f64c6c88881990a25058e3be8a1282bf01f4898414f9fda3dd41268ed4824f37fc1268e52821341dc5f78e45049a23547cd405b80b64402013c7630212216c2e292bb01ee00a401381e125c503de1cd864926ca297a013c14f0212017c040801319b6009c42d8d1d0326010495d866b005219f4043801d07ae0fcc07b812701e200142e9829705660b4c0b18515051a1bac0db81a302bd06de12681b7038307047358e3f093e)) (q (ReplayFast.packedGroup 6 0x2fe140827b045a2fb43fb9039111e097c6a380ad81161114071926b16c60242055cf17049e3462051cf1704a23462048c04f2099022616e8a1480db01b47548f9b011209347aa408985f634dc7cd806d049e3aa2036c0411a6e3e6c03682511ea901b616d822f002643b46de86a91f3e40c471b90731a6e00647ce8089051e01b414a80eb1e0e4e441359257050a0c12044c089206238dc3548f9f20e634dc00c8f9d001e36f4297806d1e0d022640e8f5501124d647cd82511a6d02267ce800f1b7a022413a852f1e0d02267aa84850d7a07fa036c13b00da02a41658f31057a047c342881b06820b6c00c828f1d8a0d941b1828905fe50042d586e3052901e615e809080eb341c13b8d5080e700a454f8ba513be2e4410f8ba880a3106c06c404d932640ba013c1551c55007690d8d50803712a4a494019809a006431f867b0cfa009c039806d0036007415183ff0d4e178c09e401ba6be009c039806d02ce006431e86370cf619f4147801b0886147402891fb0e860cf2028c9b503ca152200dc52f00a24d7c03a802700e601b40b380ab003603bc255811080eb4d7c013807300da059c0568c7280e70144013852f003218f431b867b0cfa4d7c00d8073003a021c0b382a1015a2e7403c80f280e7114415282a080a3009c00c863d0c7e02ac028935f003601cc00e82a3054a0aa417a83ff02164742039c08703de059a013c0270cfa19ec19182fb09c614bc00c863f26be006c185807300f20a841d981850d8201d43624079851e0a1c00d80ad13ce02fa039c08900f201cc655895a8113022403b8cab1275022665589c2804f19f433d83230e360bec271852f003218fc21480ab26be006c185801d05461144147882304f6022415080270d3601cc65589c8804f006c00c863f003a062c18f84e300a219ec33e830b0c362a341f08027019e028c03980c119562582051c0c1014502de761824f1f99028e5018e5b13a502265ac81850d821b1403985471a321bb46a340198cf619f400c83230112039c00e40898cfa19ec00c935f05f60c8c29780ab0616028c0448511015a138c05b80e78b8e48ea05bc095192e0ecc4dc82a101de093c21c8dd881474d7c00c82fb0a5e02ac028867b0cfa006c005901d0bc6147443481d301e2252c28981110c1a02b415040898156028c67a82fd263e0cf439480890a51028e3c1801909c6014433d867d0616138428980ad23ae08f404a89f880330a3c9af80e702ce059433e812500a219ec00d926b016e176412e81230d12162c19082c500220064245941b014502de9af80e702ce059433e81250cf61e0c05b8c4709be0cd419e890d263d02de5ce80b71541059e9ff8fde82cb19f407381250cf63f444bf901d0a3a415417f823d0d11049609282e707fd039e00d80870322010c07340ab80a24d7c00d8ecf1fca093c6a68023010e0a940c840518cf6306400d816f010e059c05687670a7a19f49af852f02ee1b6c2b0852102ca01440c38567088e14744cb865727e2025452a87510e160624055856e830f1d9c2cc863d077e33d4317417782de1d9c00d830b12fe061c2cc85c7077e33d40bb418986160ccc17c87dd0edd061e0b7897f0a5e059c3b3867d030e062419982f9051e08ec0e741898a92142c3874187803619f4185878305fe1b640ef83ab077e05de04a8621021105be0b387670cfa007415185c7089a05942b386090db605ba0b3c7670cfa0cf40b3801d0546171c22681650ace1824373816f87b620320b3d2c50036021c19e876726be0bf43c9828f00a20a1c11c8621081216820b2c5c7230104f61f09096819f197400e83ef0a0e13a412d40c18aa60622026c295003700a4026801b0196030410d80c7037a4c6c067828e803701343c980310fce1d54014801b073649941b582df05ba0454147810d04f606740b0401b809a05bc17d875d0ea6045409e801b02cd01360b7803105f600a47c384c303da086c0dd82c9009a171c0b2875d0ea604f4982816682cb2ad41b4404d80620bec26181ed02de00a43aa81bb05be086c10293911f0e186c0b2853d0ece19248bc8b0b0f061c6c686804d09c62a8438f416580620bec26181ed02de00a40dd82dd05be0a3c13d82050c3605840bb818709c621a40b287cb288e19449ef8b4a830f02c400b417780b621a4508416f85120a3a09ec3090279059e300813c82cb4f843e5408981120594057c65d051d0226044867b015d0596a00863b0c6a081a027c04f07fd056e5ab815b02ca0cac06c416596ea32aa0adc28f04f6005c14a813581b209ec00b896700e62d5c1958211230e20fc3eb8135043250245d99465175904d64b390c5175504464a1807900ee24fa085c5e30e5904260b78e7b02ee26f451240638482018c0e140e7a5e6007206bc5e506d102de16f876314920a0a057c63b0c6a37442e740ab86b60cd2052c59b0b4e182c1b340a38852196204ac3d700b6021c5fe405b87be2ff41eb811305f602bc05b809501ae116422f810b00b64de405282290aca158c2858af5007e30ec5fe811307ae02dc04a80d708b20f7c02d80a50156039a02dcbfd02260f5c17d80af1ec602dc04a80d70852116422f810b00b6045c1ef8d99202e3a9c0c38d1d02222bc4084405b87be2ff41eb80a3158e149c9bc8c231b322bc402d8108821701045fe40d797fa) (q (ReplayFast.packedGroup 6 0x565b38f72802700a4009808709e1004e02483910002015400980bd002a117c29e830b1cf6025432e940102a209ec014852f215e316415982fb0495005654a8a8507ba2ab2009c001000a01241c89469087651c46e5824d05f63dca002c0050026361a002c0050082014a002c2db000a01241c89031245241cc118822f1ae23774902859d002a024c0fc82f1055a3682002c065009640c4002404b8122012a002cd7100ca001466e817f1b56027c03180491bba12f402586eb19ba05fc6d5806505b60cec178803907222f1c40f884d240a1a8a04fc065000a33740bf86a91b55024e02482d5108a20641658bc71b41001600280650096161c90f406580960194048c3311b55019602586eb0dee0bec0248391240a012c37590371bba00646c380491ae22e2402ac52f1b31012e02582fb1bb2012c6d5824d0082361a025c40d00923374017839100aa377402980191bb648140328d710096374c2058683038a1d0464f8dd680cb012413380638596368202accdd0d5236ac0bf90d31ae1004e6ec8dc1049a001617d8daa800319f400080050cb611cc0fd926b014a46c4009863d0c7e103c03180191672435c34b91411581004e33e8001000a46c432d86790026001493580a50cb618ec3948b3903b5004e00080050cb619f423980f524d60852000c001000a038c1fb802901ce0006011801307ae000400280948027038c00940019aaa171c1c894450001004e00283fb003200a427885c9001e08cc009806510ee0244049923700aa34aa049c1a104a23d9a048cafd246e3dc2029c0531bb1019600c84f123a60ba4048400581de024c05d8019013e00141f9901900ca17242784005800a024e00c809f00d6178c122802901250016077800508d9027e33e867b0032011407780290bc6444450380050e2e11b423d80b104ae134c76b809e800b02ec00240b18bc60efc00c804522223f440788ae101de147438b846d08f602ec5a2825709a648fc1688561031a1d4413480b1026903c600c804500c2050c7e98c691e6a182c23640ef8f5e05c2048c0bb005200640488a06817719f433d80e30c7e18f405d80ef2882178c80e8cb9039d03be07180bb0cfa19ec31b863f0c7a00642f1806b0aa240742d683bf029632e412b9233289207cc0f584470896104c099836881cf006450340e38722012206acb0b1935034e25e84a51c99033e2d586210add0336021815c818b16ec2da8fea818700d464140c1a46e325a05fd09b017e48dc06c891b192d02fe28e809481730d1c6a840b7a2721eb435b916106c20d7416340b58206124a056c7a903aa2a42049d01d0476197428585130a3a0f3c05e80f1201d02460b18512810b353c37a8d2a80df16c47694049809201b4147806f05ba0a1c04282fd018902162b8806e80e33b547f6824f1aa501be6aa819309e101260368d550091015e6788e5304a238aa029cdab04a23372027c0a31df9012603680850001009605e833e8017049c715400189e20a3c03680ad1a0e006412c827b1da20a041448e7900020acc005804f1d960094024809301960cfc19a844f06d61b743d681b50561013e15983bb0fba312c1378198804b0acc00c8ed3004a42bc16680910852113c2228ecf07fa3b0a012c7dd0b964b9c767804f12663b0a005ce79044200647698dff1b0e366405c8c51011a202c43a87cf00163b2c1c381210f7e014c0378057016a3ae40d68145181642bc74487dd02ae05ac9a0400b85660eec3ee80cd1896066436d81b480030a0473c822105123b4468380191da637fc12c827b004a012405b8d8718a2023440587df0172000476580710016047c09b8e8880171f3c3ef800b0f7d01c66838383070a3ae47618bdf215e046c0b38e891816060414c400b9b0e01c4037814710e6302c08d8ec280031f7c683838702421efc038805700023ae424e800b02cd02e66c38c51207222c440587cf011a08842d88c3d085241a405c92cf0bce03fc03780fd035e06c460584411d860e14376896d0f7e1c8408e8121209e146a05bce7900323b4c76885b1016e10a42228ec3111e40e4458859720d902de00c8ed302520a5406a82ed1d9e0544a0091d11f1a3b0a024c28705120a0400c8d9900920a546c28151017a50048bc89e70c3900961408e79050e006413d80b71b3204540498445004a3b0a049c049051233bc2a18cf500d2166404840258126012400c8ed30bfe10a422780cb01863b3c012880b119e098c1a0836305920b7c55b90571da90096049838504421f0497585171d9604dc1018e89004a047c02987be816f00a41408e7900323b4c76885b104f6054c2f785f1016e02fc0278ec3111e202c81c87c111624b6c214844f019618cc9758ecf0a9e05ea027c44501c6013c1da40bf81f6088468380191da6361c2618c51011a086c4058809100e05ec3e788a9181621cc761811b1d960e1c090812d0f763b5403882df130502de07d82811cf20064769830b04f616642e58cf51daa02dc6c380d30986314423f821b1016202473d87cf11520e7c439812d0ada3b0c28f8eca816f150c0b98ecf097612b47618c5301c603e2056c01904b20a3c13d806d050202ac6e585bd0bfe2c6413980bf049e030411688cd0fee370481c888f04be02b405b40c185660ae419a82f91e8502fe00c80bf05660ae419a82f91a41) (ReplayFast.packedGroup 6 0x405c5708117019a012c0f9804302264f5c96083ad246a1c542ce845b031e1572025c1f300864b0438a855d0a46013201dc03b00fa2f2201dc03b01c601f408980d1012a0184218901d12fe418c0ff82af00a900ee025803b00fa00a405385df1fa211c433387b30c1e17642f1897f02ea418c212829f06ae14c459b404b91ee00ee025802900fa044c00288dd1ee210cc01d805302f1012e03e802b01c6343404a912b00e617bc0688f7080771d54873402da1da0012015c02902a600b401d80190a5e0bec0208d99011209840868115051e01241c8802b071a0a2412783e91da6012c0b3870b0b02001c0978278809700a4271818108022772020cdc91aa100ee016802902a6010402a802d0075010601684f1022600ac0148153005a13c401187150eaa01241c890e701421d8c16b836b06d2192430582d31ffe0afa016c029005600b402087550b92474c9ac9103230a27947c384c30022086c0838579048e182489c827e808300b4024802b0dd6012c40e8041022630fc167805700de0284070800d00c901be1c88f75124e099c796404180820a3c016804b27220a0401480050056054c01782cf1f4e0382032c02d00520a3c0758049072200ac03280a9022a044c84680470b36328c82283691996035c1ba81a512a60fec04a8a3880cb00a4002804b02a60124062802d005630fc167836900c603847b98e2b1e5a3dd413a807880c725440209390809700b4147802b046243b411792292176328c2cc84c300223e1c10d824705020034665402d851e03ac01582fb05c20b6c9c88f8709860cd410d826b0a5e0d8c3d68209069a1a22015c02b0052054c592800f003200c4016400f80920e44297803d05f60cfc26082df001e0e348aa8cd304e6012a01ec4d9005e4234002402b8052054c592803d0056001402a8053807a1304297802fa2da3dca015c02902a62c9401e80490722044c02782e121da17347ba8f73124e34ac159802f036e3dbc20c80570de60b3c0158f2c809f044c01e804e801f1364132833f206e0cf4164826105e2003c16a404f80920e4427886f70ba100f600c87550b92439c01dc11309e100de0638096805b06ac0148b252789005655985011319004e0699490801f211440c8bc71de63d141398e88800f3b546838dff1d1212f40154001800e003c00a80010a5e0e32003c007051e0054014802d001e004c2148cbd1fc900b600380151fca003c14780130152000432e9401017a3b447f5866b007a0c2c4de820b15262a44542803b042e0124224802d0526321c7e6400780020a3c32e9401017a09ec00a8037000e0a0478b4007802a003c76880011fd619ac0d188b1116e22e481c884d1002012400381cb26960f8c7f6403d80020a3c05e801503fe3dc201bc001002a3fac01b8001002a3fac014843d086e3764176806c8077082c5498105042e40948fb4015807a000414791b90f2e003c00980a90cba500405e8015009e00a4071806d0076093c12680532042018c42d8d4c80c710dc33580631522082c54986f91511018e014866b06da461c9ef883f106e0f943eb838f020a17ec2fc894f0dde2292029c01500020a3c01e800f0026038c036824d049e46e43cb80a9009e19ac23880530a7a10dc22a8a85040223e45514053a122082c06f8a86807b0a3c140803d002a000414780bd001e004c143824d0c3a279c26c403d802a013c1398001051e1974a00800f0026093c01e90a910b6346201ec001051e1974a00800f002a0544126828122f21362012c2e51429005600a800f004a37fc000802902fa01241aa809b0722106422a402580a6013c000800f004a00a4335803d00c604a40368065085211244658ec3109217f4459890b0e7201c4683806f1daa12f40158e890592433a038c029056901960148cbd0079018e42d8064807b003c03184f1001e00f40318001090a00a45f487b11d2e08ac46e8c770371018e0078ecf00c601be0008151015e5004a1b828f05020b7c8088c5880cb003c278406380a6013c00780290cd63b54032806d05da018c76140659daa04ec01c8b09036e17fc15987dd013239e2031c5fd16120122029c00f00a6341c1f4804880a7014c1eb812a80a7003c5fb8048809f003c000804f1da5003e0078014809f005442d80012391012e1f482fb1aa100ce29780aa804b16dc0374015851e0004009801505b6009200ac0010026355400a919b000a01b421d804a802b005400980011aaa01b40628005006a09ec01983d70732211481c852f00a63144020804e80a700047b980010026012e0208864806700046aa806d0cba500405e80290cd600cc06881091ee606b40d3852f1df900ce0008d5500da031413d80290cd60fa404a80831aa214bc669871918a1005600080131aaa01b405e827b005219ac0028feb1a3e00540198f7101a202540418d4f0a5e3c5c03b815e80670b6c81886a904620cdc7298fed05e2417c4229039103231445e38f1704da3d0a00ac0011fd63554036827b07ae0404422903918a214bc78b401380260bec02940138002004c1eb866b000a012c7b98e97002a00cc071806d231e0e3c2ff82811df9012e02581ff00020152029c4f105020c2c000865d2802004c0258d9901c61004271805311e2117c33a4053861610042718a0b0d8a14f464a869f268601c2025c0010179)))) (q (q (ReplayFast.packedGroup 6 0x140ff81f705b20032009c32b002617d459a40138c563302008c009003e000c008817f187e015a008c0030056353c2f7852f1a3230fc0018cf10012007c00a83250022000c6a880e300da0314214802b01f620746a9827d10ce18a469080c3059e00b2008c013002a10a400480e300da007c00180290c3600c42e4936507361914305841f26a2060c0b68233211a474c0088005059e0f440118bf11a8233c46a980591a41008e004801f000605fc02b4013802a007c40e80db059e008c00980310cde4412011c0030ef61eb407288dc8027007c0018045103a036c167835d187e066c7e78013022a42342cc82c7016e2682009cfcf003e036c0d98003008a038c036939106261dc4009863107f5005600a84290e720024071806d003e000c61f881d14e2276c0bf8085029d006e0158003173d00561eb80e3003e01b402d8015003610a4013401b8006086c06586031f0e052200ac0e30bc6016a004c0e300da007c00180150012006c14780eb004610a40f48026804701b401480510c92008a013c00310fa0dac16782e916ba29c418e89da8047000c05c401b8012007c01580030336006c0118045051e138c2f88027276a30443d387730ca2271c23891a3080605344e6402781c6002400d806d01b20e4c4e440238036007c0cd897280370024071800314124f7a004c01501c601b400f802b000600242da80c50b7616fc3398031118e22fc44c88bb0036066c4ba87a7041a16a42c2401b806227847f6802905b21d2c29e80f680130054071806d003e000c07d80a1001230fc02b852f0072028c1b4836b01ae0d0400d803107f6219480e806b0836014402f8cd9000a150c0648408803702840689105244602a403140098006011400a80e300da30fc40e801b01b200240098023022a43b455c8535016d002600d800900470014071806d006a006c06c8015103a1ce400f800301f614bc051920b10d6036c018815901a1002600a8c3f01c601b400180fb21da015c15982cf072e002456c401b802a207461f801f014200ac001801b00464614432862b131d008e214801f0142038c0368003000a10ec059803110d5006e21480e300da006c00280b300620adc25e94728037007c0cd801501c601b408a80470eee0b642738013003605a42668c050a190076001801c804317c4015401f802a007c6aa8003008a138c14780210046000c6aa800b0a5e01142718289278a000c01883fb005e001402390ed00d24902011c003001614bc02280230dce00ec28780270062173401e403b9aaa000c7e89318804f008c18386e70bc20efc0018d55001614bc02282390a1e00c4537802f000a011c2a181c9224e1022011c01f1aaa000c02284e3004340741fd93c4803f000c6aa806d008a1bac147801f0dba1c047628003187e0b3c0378e2a803f007c07582890042078c2bf85f2803f007c2978003008a00a42f1806b203a42cc7e8830d077e078c23880231f0e5144002802f0b9236ec0744023822a011ca13807f104900860018d5507f6007c493852f008a138c015802900423e1c08c8005043601ec0174021a30a1f147b9401f80063554493804509c6007c1fd83b2803f3554036852f1dfa000c0228d2b0bc601ac80e90b31fa208fc36e827b08e23dc40f1801f108a40e4010825f01160234002804703ae43b2010c0290bee17fc9298f72803f1b746aa802918aa078c21486490e8a466c0df841c802b000c278400b8052054c0ff8015001617bc5054015851e07fc00f8021130e13dc014815311d2502443080148043000c2718045067e0acc00f81ff00422a4427d8a888043012400183910052054c010883b1006008c01383e7153d009e2718391082d008e02484fb0a0638b4129400b83fe00a40a980ad1416061423a800a803f00a4219800309c6038c200400b9522261c2f785011c92084c60888950eea4d52001c2fb007601f408780430006522c0308431010200fc011800b0e2a301400f828f04f60bbc434901d060618bc0b0401f84d613444bf400b8046002c01d807d0006522c00f809d0afe0aac09f401f8046000c03e8027003e215c2128131061d007e01d807d0006008c00f800b008625fc03e815b202e044c025813102ea190c24c404b80fa10944a390b10a5a02fa013c00b0046056c0018061010200fc2188043022e043c03e84b10a16134421288570382009c12691088047008c001807d003e044c0218459102e117c01d948b021e25fc68684d1081e033a011c113003e010c22f8459000600ec03e8117021e1c54347830e803f00ec03e80032916010c089802900461c547c493470c2203dc9b280d48017000c218803b00fa522c02180290852002c01186108017044c09c40038086045c089807d003e0134001919b1a3e002c148824d182d002e21481f501d9000e00f8117021e01f480b803b000642ec0bc92270b3a525c02e80b50ab9000e0268043012a01b40628113000a00d41cc884f0fa201f407d804b0326262454c80030282002a026c01f00860254089803b00fa00a43aa80230ece4d6432493650852111c036800504aa0c441cc82c5109e1f4404781fd00cd007e0218113007600a400f804d0ec603da026c03b0086007c2c38095022601f422f88f1152a012e0898054803f0254089807d0e2a007c011845f11e20302021c03b00fa) (ReplayFast.packedGroup 3 0x24015824f05022564541898900160374199865111da2a5a00ac28f0006003c159822500120064185801500920a040208a8322f6194c7164015800600846a7400f801e004e0868009051e0cd401b833f05120dac11b83628023002400c80031b95003e11280090032000c002800f00ea093c514400f8092002400c80031b96003c2e18005000603ec21d80c30065003e1c8800300120c2c50884e300360612006c00900320c2c027800e8013000c2788009003e00ac0148011187e003432480130039003661f80110012038c00f8029065a003400e878f230a1d9c3058268801b007c008832d01c601b4015843b0c56)) (q (ReplayFast.packedGroup 2 0x9ec0078049000e1c2c0128ecd1bfe12cc00b400780920e44001800f22aa002400c8ed300260b74164800680231304004400f802a0a3c001800f0022002402483910502303c055833304e6002a00ac28f0006003c0088225001200ac00a80490be22f84140901d12b20ccc0054015802a0a3c0078011044a) (q (ReplayFast.packedGroup 1 0xcd410d8a6706c61eb43958688800b003c004801900920e440038c170052001400180c501f645543ec8055018639e2003c007001a002a003c009051e) (ReplayFast.packedGroup 0 0x1052a000c004800505c20b6c008828f0986)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32719 : (runProg 6 (evenMask 217) (s32719,get4 s32719 0) p32719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h83 h84 h86 h88 h94 h96 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7844,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z5045 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6032,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2712 49),Z7047,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3722,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u83 Z1156 83) 88),(R Z5360 u86 86),(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2107,Z6488,Z2107,Z2107⟩,⟨Z2912,Z7201,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z4152,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1377,(R (R Z5535 u96 96) u106 106),Z1377,Z1377⟩,⟨(R u48 Z2261 48),Z6754,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3100,(R Z7431 u116 116),Z3100,Z3100⟩⟩,⟨⟨Z580,(R (R Z4937 u76 76) u86 86),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5752 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6907,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3252 127),(R Z7682 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5113,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1919,Z6132,Z1919,Z1919⟩,⟨Z2761,Z7102,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R Z5381 u86 86),Z1264,Z1264⟩,⟨Z2142,Z6600,Z2142,Z2142⟩,⟨Z2978,Z7236,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4548 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,Z5580,Z1406,Z1406⟩,⟨Z2327,(R (R Z6811 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u63 Z3136 63),Z7479,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4966 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1751,Z5781,Z1751,Z1751⟩,⟨(R u113 Z2530 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z7754,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u83 (R Z964 u81 81) 83) u84 84),Z5160,(R (R u83 (R Z964 u81 81) 83) u84 84),(R (R u83 (R Z964 u81 81) 83) u84 84)⟩,⟨Z1955,(R (R Z6208 u40 40) u104 104),Z1955,Z1955⟩,⟨Z2796,Z7135,Z2796,Z2796⟩⟩,⟨⟨Z275,Z3828,Z275,Z275⟩,⟨Z1303,(R Z5403 u86 86),Z1303,Z1303⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,⟨(R Z3014 u106 106),Z7264,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z472,(R Z4749 u76 76),Z472,Z472⟩,⟨Z1447,(R Z5661 u96 96),Z1447,Z1447⟩,⟨(R u48 Z2350 48),(R (R Z6849 u40 40) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3194,(R (R Z7614 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z707 94),(R Z5000 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1796,Z5831,Z1796,Z1796⟩,⟨(R u49 Z2550 49),Z6997,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R Z7781 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1048,(R Z5331 u86 86),Z1048,Z1048⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z7162,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1328,Z5464,Z1328,Z1328⟩,⟨Z2241,(R Z6728 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z7283,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4858 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1545 94),(R (R Z5725 u96 96) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2373,(R Z6878 u116 116),Z2373,Z2373⟩,⟨Z3220,Z7651,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z735 15),(R Z5020 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z7024 u116 116),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3420,(R (R Z7825 u40 40) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R Z7852 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z5054 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,Z6064,Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z7051,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3735,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u83 Z1162 83) 88),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2122,(R (R Z6544 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R (R Z7220 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4428 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,(R Z5544 u106 106),Z1390,Z1390⟩,⟨(R (R Z2289 u106 106) u112 112),Z6759,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3110,(R Z7450 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z588,(R (R Z4942 u76 76) u86 86),Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6911,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z7687,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z876 20),(R Z5140 u96 96),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1924,Z6152,Z1924,Z1924⟩,⟨Z2768,Z7108,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1277,(R Z5385 u86 86),Z1277,Z1277⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,⟨Z2989,(R (R Z7250 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R Z5599 u96 96),Z1410,Z1410⟩,⟨Z2331,Z6819,Z2331,Z2331⟩,⟨(R u127 Z3153 127),(R Z7486 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4972 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1760 u106 106),Z5788,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2535 113),Z6973,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z7758,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z5173 u106 106),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z1959,Z6228,Z1959,Z1959⟩,⟨(R Z2803 u86 86),Z7144,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z286,Z3832,Z286,Z286⟩,⟨(R u94 Z1315 94),(R Z5411 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2217,Z6696,Z2217,Z2217⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨Z481,(R Z4790 u86 86),Z481,Z481⟩,⟨(R u94 Z1478 94),(R Z5708 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2355,(R Z6860 u116 116),Z2355,Z2355⟩,⟨(R Z3201 u30 30),Z7622,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z712,(R (R (R Z5005 u76 76) u96 96) u106 106),Z712,Z712⟩,⟨Z1800,(R Z5842 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2574 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3372,(R (R Z7798 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5337 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2015,Z6432,Z2015,Z2015⟩,⟨Z2855,Z7166,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1332 94),(R Z5488 u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u48 Z2248 48),Z6735,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3068,(R Z7287 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R Z4884 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5731 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2394,Z6884,Z2394,Z2394⟩,⟨Z3224,Z7663,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z742 79),(R Z5026 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R u20 Z2656 20),Z7029,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3452,(R (R Z7829 u40 40) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z5079 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1900,Z6084,Z1900,Z1900⟩,⟨(R u113 Z2739 113),(R Z7079 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5371 u86 86) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2133 u106 106),Z6564,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z7225,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z390,(R Z4520 u96 96),Z390,Z390⟩,⟨Z1397,Z5557,Z1397,Z1397⟩,⟨(R (R Z2293 u76 76) u112 112),Z6763,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3119 u116 116),(R (R Z7468 u40 40) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z618,(R (R Z4946 u76 76) u86 86),Z618,Z618⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨(R u49 Z2516 49),Z6915,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3260 127),Z7744,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R Z5146 u96 96),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z1932,Z6176,Z1932,Z1932⟩,⟨Z2776,(R Z7115 u116 116),Z2776,Z2776⟩⟩,⟨⟨Z263,Z3810,Z263,Z263⟩,⟨(R Z1287 u81 81),(R (R Z5390 u86 86) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2150,(R (R Z6636 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2995,(R Z7254 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z447 65),(R Z4651 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1414 20),(R Z5606 u96 96),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2341,(R Z6826 u116 116),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,(R Z4981 u76 76),Z689,Z689⟩,⟨Z1765,(R Z5799 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6978,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z7763 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨(R u20 Z990 20),Z5185,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1969,(R (R Z6324 u40 40) u104 104),Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R (R Z7154 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z295,Z3849,Z295,Z295⟩,⟨(R u94 Z1320 94),(R Z5424 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2224,Z6714,Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z485,(R Z4815 u96 96),Z485,Z485⟩,⟨(R u94 Z1482 94),(R Z5714 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 Z2359 48),(R (R Z6867 u40 40) u104 104),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3211,(R Z7631 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5010 u76 76) u96 96),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1814,(R Z5850 u106 106),Z1814,Z1814⟩,⟨(R Z2593 u116 116),Z7014,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3380,Z7813,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3699,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1082,(R Z5342 u86 86),Z1082,Z1082⟩,⟨(R Z2027 u104 104),Z6456,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R Z7171 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3886,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨(R u48 Z2253 48),(R (R Z6741 u40 40) u104 104),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3082,Z7292,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4905 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5736 u96 96) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u112 112),(R (R Z6894 u40 40) u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3237 63),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5034 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,(R (R Z6001 u40 40) u104 104),Z1848,Z1848⟩,⟨(R u20 Z2666 20),(R Z7035 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3462,Z7833,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5091 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1907,Z6100,Z1907,Z1907⟩,⟨Z2750,Z7097,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R (R Z5375 u86 86) u106 106),Z1236,Z1236⟩,⟨Z2138,Z6580,Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z7232,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4528 u96 96) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u20 Z1402 20),(R Z5566 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2317 u47 47),(R (R Z6786 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3123 u116 116),(R (R Z7472 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4951 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1735,(R Z5772 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2525 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z960 83),Z5154,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1942,Z6200,Z1942,Z1942⟩,⟨Z2787,Z7131,Z2787,Z2787⟩⟩,⟨⟨Z270,Z3817,Z270,Z270⟩,⟨Z1296,(R (R Z5398 u86 86) u106 106),Z1296,Z1296⟩,⟨Z2154,(R (R Z6648 u40 40) u104 104),Z2154,Z2154⟩,⟨Z3006,(R (R Z7258 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z455,(R Z4737 u76 76),Z455,Z455⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5625 u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2345,Z6842,Z2345,Z2345⟩,⟨Z3177,(R (R Z7605 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u94 Z703 94),(R Z4985 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1783,(R Z5817 u106 106),Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z6992,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7767 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3654,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R Z5325 u86 86),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z6344,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2837 127),Z7158,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3861,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1324,(R Z5454 u96 96),Z1324,Z1324⟩,⟨Z2236,Z6722,Z2236,Z2236⟩,⟨(R u127 Z3049 127),Z7279,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4842 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1499,(R Z5720 u96 96),Z1499,Z1499⟩,⟨(R u48 Z2363 48),Z6873,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u94 Z3216 94),Z7647,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5015 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1820,Z5868,Z1820,Z1820⟩,⟨(R u49 Z2597 49),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7821 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3710,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5349 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2084,Z6472,Z2084,Z2084⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7195 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,(R (R Z4096 u76 76) u106 106),Z349,Z349⟩,⟨(R u83 Z1369 83),Z5515,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2257,Z6747,Z2257,Z2257⟩,⟨Z3094,Z7424,Z3094,Z3094⟩⟩,⟨⟨Z568,(R (R Z4914 u76 76) u106 106),Z568,Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5742 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6900,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7674,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5040 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1866 u104 104),Z6012,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2701 49),Z7041,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,Z7839,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,Z7845,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R Z5046 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z7048,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3724,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5363 u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z6492,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z7215,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4272 u86 86) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u83 Z1381 83),(R Z5536 u96 96),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2262,Z6755,Z2262,Z2262⟩,⟨Z3101,Z7432,Z3101,Z3101⟩⟩,⟨⟨Z581,(R (R Z4938 u76 76) u86 86),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5753,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6908,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3253 127),Z7684,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1920,Z6136,Z1920,Z1920⟩,⟨Z2762,(R Z7104 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,(R Z5382 u86 86),Z1265,Z1265⟩,⟨Z2143,(R (R Z6604 u40 40) u104 104),Z2143,Z2143⟩,⟨Z2984,Z7237,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z424 1),(R Z4552 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1407,Z5584,Z1407,Z1407⟩,⟨Z2328,Z6812,Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R Z7480 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4968 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1754,Z5782,Z1754,Z1754⟩,⟨(R u113 Z2531 113),(R Z6968 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7755,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u83 (R Z965 u81 81) 83) u84 84),Z5164,(R (R u83 (R Z965 u81 81) 83) u84 84),(R (R u83 (R Z965 u81 81) 83) u84 84)⟩,⟨Z1956,Z6212,Z1956,Z1956⟩,⟨Z2800,Z7136,Z2800,Z2800⟩⟩,⟨⟨Z277,Z3829,Z277,Z277⟩,⟨Z1304,(R Z5405 u86 86),Z1304,Z1304⟩,⟨Z2191,Z6672,Z2191,Z2191⟩,⟨(R Z3015 u106 106),(R (R Z7265 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z475,(R Z4761 u106 106),Z475,Z475⟩,⟨Z1465,(R Z5665 u106 106),Z1465,Z1465⟩,⟨(R u48 Z2351 48),(R Z6853 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3198,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5002 u76 76) u96 96),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1797,(R Z5838 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2551 49),(R Z6998 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z7794 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3672,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1049,(R Z5332 u86 86),Z1049,Z1049⟩,⟨(R (R Z1998 u40 40) u47 47),Z6420,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u127 Z2849 127),Z7163,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1329,(R Z5466 u106 106),Z1329,Z1329⟩,⟨Z2242,Z6729,Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R Z7284 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5726 u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2382,Z6880,Z2382,Z2382⟩,⟨(R u94 Z3221 94),(R (R Z7653 u40 40) u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z5022 u76 76) u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u113 (R u83 Z2636 83) 113),Z7026,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3432,(R (R Z7826 u40 40) u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z5055 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z7069,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R u83 Z1168 83),(R (R Z5367 u86 86) u96 96),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2125,Z6548,Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z7222,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4472 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,Z5549,Z1394,Z1394⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6760,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3113,(R (R Z7454 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨Z589,(R (R Z4943 u76 76) u86 86),Z589,Z589⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z6912,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z877 20),(R (R Z5141 u96 96) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1929,Z6156,Z1929,Z1929⟩,⟨Z2769,(R (R Z7111 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z256,Z3793,Z256,Z256⟩,⟨(R Z1283 u81 81),(R Z5387 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2147,Z6624,Z2147,Z2147⟩,⟨Z2990,Z7251,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R Z4593 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1411 20),(R Z5600 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2338,(R (R Z6822 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z7487 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4973 u76 76),Z669,Z669⟩,⟨Z1761,(R Z5789 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2537 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7759,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z984 20),(R Z5175 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1960,Z6232,Z1960,Z1960⟩,⟨(R Z2804 u86 86),(R Z7149 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z288,Z3842,Z288,Z288⟩,⟨Z1316,(R Z5415 u86 86),Z1316,Z1316⟩,⟨Z2218,Z6700,Z2218,Z2218⟩,⟨(R u63 Z3019 63),(R (R Z7272 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z482,(R (R Z4792 u86 86) u106 106),Z482,Z482⟩,⟨(R u94 Z1479 94),(R Z5709 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2356,(R (R Z6864 u40 40) u104 104),Z2356,Z2356⟩,⟨(R Z3203 u30 30),Z7626,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5006 u76 76) u96 96),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1808,(R Z5844 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2575 113),(R Z7006 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R (R Z7799 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3683,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5338 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2016,Z6444,Z2016,Z2016⟩,⟨Z2859,(R Z7167 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1333 94),(R Z5489 u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2249 48),Z6736,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3071,Z7289,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R Z4887 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R Z5732 u96 96) u106 106),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6886,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),(R (R Z7667 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5027 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1838,Z5984,Z1838,Z1838⟩,⟨(R u20 Z2657 20),(R Z7031 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3456,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z5081 u86 86) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1901,Z6088,Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z7080,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5372 u86 86) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2134 u106 106),Z6568,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z7226,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4524 u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1399 20),Z5558,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6781,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3120,(R (R Z7469 u40 40) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4947 u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1723,(R Z5768 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2517 49),Z6916,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3261 127),Z7746,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R Z5147 u96 96),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z1933,Z6184,Z1933,Z1933⟩,⟨Z2778,Z7116,Z2778,Z2778⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1288,(R Z5395 u86 86),Z1288,Z1288⟩,⟨Z2151,(R (R Z6640 u40 40) u104 104),Z2151,Z2151⟩,⟨Z2998,Z7255,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z449 65),(R Z4652 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1424,(R Z5607 u96 96),Z1424,Z1424⟩,⟨Z2342,Z6827,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z7596,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4982 u76 76),Z693,Z693⟩,⟨Z1770,(R Z5800 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2543 49),(R Z6979 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7764,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R (R u20 (R Z992 u19 19) 20) u24 24),Z5186,(R (R u20 (R Z992 u19 19) 20) u24 24),(R (R u20 (R Z992 u19 19) 20) u24 24)⟩,⟨Z1970,Z6328,Z1970,Z1970⟩,⟨(R u63 Z2815 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3854,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1321 94),Z5429,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2229,Z6716,Z2229,Z2229⟩,⟨(R u63 Z3030 63),(R (R Z7276 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z491,(R Z4819 u106 106),Z491,Z491⟩,⟨(R u94 Z1483 94),(R Z5715 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 Z2360 48),(R (R Z6868 u40 40) u104 104),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u94 Z3212 94),Z7632,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5011 u76 76) u96 96),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1815,(R Z5851 u106 106),Z1815,Z1815⟩,⟨Z2594,(R (R Z7016 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3392,(R Z7815 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3703,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1083,(R Z5343 u86 86),Z1083,Z1083⟩,⟨(R Z2028 u104 104),Z6460,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7189,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4008 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1363 u19 19),(R Z5510 u96 96),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨(R u48 Z2254 48),Z6742,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3085,(R (R Z7416 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4910 u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5737 u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u106 106),Z6895,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7671 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5036 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1853,(R (R Z6002 u40 40) u104 104),Z1853,Z1853⟩,⟨(R u20 Z2667 20),Z7036,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3465,Z7835,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z5095 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z6104,Z1912,Z1912⟩,⟨Z2753,Z7098,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R Z5376 u86 86),Z1259,Z1259⟩,⟨Z2139,Z6584,Z2139,Z2139⟩,⟨Z2961,Z7233,Z2961,Z2961⟩⟩,⟨⟨Z406,(R Z4532 u96 96),Z406,Z406⟩,⟨(R u20 Z1403 20),(R Z5567 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2318 u47 47),(R Z6790 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3124,(R (R Z7473 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4955 u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,(R Z5773 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2526 113),Z6941,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z961 83),Z5155,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z1943,Z6204,Z1943,Z1943⟩,⟨Z2790,Z7132,Z2790,Z2790⟩⟩,⟨⟨Z271,Z3823,Z271,Z271⟩,⟨Z1297,(R (R Z5400 u86 86) u106 106),Z1297,Z1297⟩,⟨Z2155,(R (R Z6652 u40 40) u104 104),Z2155,Z2155⟩,⟨Z3009,Z7260,Z3009,Z3009⟩⟩,⟨⟨Z459,(R (R Z4740 u76 76) u96 96),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u84 84),Z5630,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2347,Z6844,Z2347,Z2347⟩,⟨Z3182,Z7611,Z3182,Z3182⟩⟩,⟨⟨Z704,(R Z4988 u76 76),Z704,Z704⟩,⟨Z1786,(R Z5818 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2547 49),Z6993,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R Z7777 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R Z5326 u86 86),Z1025,Z1025⟩,⟨(R Z1974 u104 104),Z6348,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2840 127),Z7159,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u94 Z1325 94),(R (R Z5457 u96 96) u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2237,Z6723,Z2237,Z2237⟩,⟨(R u127 Z3050 127),(R Z7280 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4849 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1532 94),(R Z5722 u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u48 Z2364 48),Z6874,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3217,Z7648,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),(R Z5016 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,Z5886,Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R (R Z7822 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z163,Z163⟩,⟨Z1129,(R Z5351 u86 86),Z1129,Z1129⟩,⟨Z2095,Z6474,Z2095,Z2095⟩,⟨(R u88 Z2889 88),Z7197,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,(R Z4100 u76 76),Z353,Z353⟩,⟨Z1370,Z5530,Z1370,Z1370⟩,⟨Z2258,Z6749,Z2258,Z2258⟩,⟨Z3095,Z7425,Z3095,Z3095⟩⟩,⟨⟨Z569,(R Z4916 u76 76),Z569,Z569⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5745 u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6902,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7677,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5041 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6016,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2705 49),Z7043,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R Z7840 u116 116),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7846 u116 116),(R u1 Z5 1)⟩,⟨Z758,(R Z5049 u76 76),Z758,Z758⟩,⟨Z1873,Z6052,Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z7049,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3729,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5364 u86 86) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,Z6536,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z7217,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4328 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u83 Z1382 83),(R Z5537 u96 96),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2266,Z6756,Z2266,Z2266⟩,⟨Z3107,Z7433,Z3107,Z3107⟩⟩,⟨⟨Z585,(R (R Z4939 u76 76) u86 86),Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5754 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6909,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3254 127),(R Z7685 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3572,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z864,(R Z5138 u96 96),Z864,Z864⟩,⟨Z1922,(R (R Z6144 u40 40) u104 104),Z1922,Z1922⟩,⟨Z2766,Z7105,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5383 u86 86) u106 106),Z1273,Z1273⟩,⟨Z2144,Z6608,Z2144,Z2144⟩,⟨Z2986,Z7248,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),(R Z4561 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1408 20),Z5586,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2329,Z6814,Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z7481,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4969 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨(R u113 Z2532 113),Z6970,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R Z7756 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u83 (R Z966 u81 81) 83) u84 84),(R Z5165 u106 106),(R (R u83 (R Z966 u81 81) 83) u84 84),(R (R u83 (R Z966 u81 81) 83) u84 84)⟩,⟨Z1957,Z6216,Z1957,Z1957⟩,⟨(R Z2801 u86 86),(R (R Z7138 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z282,Z3830,Z282,Z282⟩,⟨Z1308,(R Z5406 u86 86),Z1308,Z1308⟩,⟨(R Z2212 u47 47),Z6676,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3016 u106 106),Z7267,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z478,(R (R Z4788 u86 86) u96 96),Z478,Z478⟩,⟨(R Z1470 u30 30),(R Z5680 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2352 48),Z6854,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3199 u30 30),(R (R Z7616 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z710,(R (R Z5003 u76 76) u96 96),Z710,Z710⟩,⟨Z1798,(R Z5840 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2572 113),Z6999,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R Z7795 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z5333 u86 86) u106 106),Z1063,Z1063⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6424 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2850 127),(R Z7164 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R Z5474 u106 106),Z1330,Z1330⟩,⟨(R u48 Z2243 48),Z6731,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3062 127),Z7285,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4861 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5727 u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨Z2383,(R Z6881 u116 116),Z2383,Z2383⟩,⟨(R u94 Z3222 94),Z7658,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5023 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1832,Z5964,Z1832,Z1832⟩,⟨Z2652,Z7027,Z2652,Z2652⟩,⟨Z3434,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5056 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1896,(R (R Z6076 u40 40) u104 104),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z7070,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R (R Z5368 u86 86) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2130 u106 106),Z6552,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),Z7223,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4476,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,(R Z5552 u106 106),Z1395,Z1395⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6761 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3116,(R Z7458 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z590,(R (R Z4944 u76 76) u86 86),Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6913,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z7739,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z889,(R Z5142 u96 96),Z889,Z889⟩,⟨Z1930,Z6164,Z1930,Z1930⟩,⟨Z2773,Z7112,Z2773,Z2773⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨(R Z1285 u81 81),(R Z5388 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2148,Z6628,Z2148,Z2148⟩,⟨Z2991,Z7252,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4617,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1412 20),(R (R Z5601 u96 96) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2339,Z6824,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4977 u76 76),Z671,Z671⟩,⟨(R Z1762 u106 106),(R Z5796 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6976,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3291 127),Z7761,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z985 20),(R Z5176 u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1967,Z6304,Z1967,Z1967⟩,⟨(R Z2805 u86 86),(R (R Z7152 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z291,Z3847,Z291,Z291⟩,⟨Z1317,(R Z5416 u86 86),Z1317,Z1317⟩,⟨Z2219,Z6712,Z2219,Z2219⟩,⟨(R u63 Z3023 63),(R (R Z7273 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z483,(R Z4796 u86 86),Z483,Z483⟩,⟨(R u94 Z1480 94),(R (R Z5710 u96 96) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2357,(R (R Z6865 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3208,Z7629,Z3208,Z3208⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z5007 u76 76) u96 96),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1812,(R Z5845 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2576 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3376,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5339 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2024 u104 104),Z6446,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z7169,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1334,(R Z5491 u106 106),Z1334,Z1334⟩,⟨Z2251,Z6738,Z2251,Z2251⟩,⟨Z3073,(R Z7290 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),(R Z4888 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5733 u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6889,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),(R (R Z7668 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5028 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1843 u40 40),Z5992,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,Z7032,Z2664,Z2664⟩,⟨Z3458,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z5083 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,(R Z6092 u116 116),Z1905,Z1905⟩,⟨(R u113 Z2744 113),Z7081,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5373 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,Z6572,Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z7228,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4525 u96 96) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1400,(R Z5559 u106 106),Z1400,Z1400⟩,⟨Z2295,Z6783,Z2295,Z2295⟩,⟨(R Z3121 u116 116),(R (R Z7470 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4949 u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1733,(R Z5769 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2518 49),Z6934,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u81 81) u84 84),(R Z5150 u106 106),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1934,Z6188,Z1934,Z1934⟩,⟨Z2781,Z7117,Z2781,Z2781⟩⟩,⟨⟨Z268,Z3814,Z268,Z268⟩,⟨Z1290,(R Z5396 u86 86),Z1290,Z1290⟩,⟨Z2152,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2152,Z2152⟩,⟨Z3002,Z7256,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),(R Z4668 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5615,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2343,Z6839,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4983 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1774,(R Z5801 u106 106),Z1774,Z1774⟩,⟨(R u49 Z2544 49),Z6980,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7765,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u20 (R Z993 u19 19) 20) u24 24),(R Z5317 u86 86),(R (R u20 (R Z993 u19 19) 20) u24 24),(R (R u20 (R Z993 u19 19) 20) u24 24)⟩,⟨(R Z1971 u104 104),Z6332,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7156 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z297 u86 86),Z3858,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1322,(R Z5436 u106 106),Z1322,Z1322⟩,⟨Z2230,Z6719,Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R (R Z7277 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,Z4821,Z502,Z502⟩,⟨Z1490,(R Z5716 u96 96),Z1490,Z1490⟩,⟨(R u48 Z2361 48),Z6870,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3213 94),(R (R Z7645 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z719,(R Z5012 u76 76),Z719,Z719⟩,⟨Z1817,(R Z5852 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R Z7818 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3704,Z159,Z159⟩,⟨Z1086,(R (R Z5345 u86 86) u106 106),Z1086,Z1086⟩,⟨Z2029,Z6464,Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),Z7190,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4080 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z5511,Z1364,Z1364⟩,⟨(R u48 Z2255 48),Z6744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3086,(R Z7420 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R Z4911 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5738 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6898 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5037 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1859,(R (R Z6004 u40 40) u104 104),Z1859,Z1859⟩,⟨Z2668,Z7038,Z2668,Z2668⟩,⟨Z3467,Z7836,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5104 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1913,Z6120,Z1913,Z1913⟩,⟨Z2755,(R (R Z7100 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R Z5379 u86 86),Z1260,Z1260⟩,⟨Z2140,Z6588,Z2140,Z2140⟩,⟨Z2965,Z7234,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),(R Z4536 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z5570 u106 106),Z1404,Z1404⟩,⟨(R Z2319 u47 47),Z6791,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3127 63),Z7474,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4959 u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1737,Z5777,Z1737,Z1737⟩,⟨(R u113 Z2527 113),Z6959,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7752 u40 40) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z962 83),Z5156,(R u83 Z962 83),(R u83 Z962 83)⟩,⟨Z1944,(R (R Z6205 u40 40) u104 104),Z1944,Z1944⟩,⟨Z2791,Z7133,Z2791,Z2791⟩⟩,⟨⟨Z272,Z3826,Z272,Z272⟩,⟨Z1298,(R (R Z5401 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2156,Z6656,Z2156,Z2156⟩,⟨(R Z3012 u106 106),(R Z7262 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z470,(R Z4742 u76 76),Z470,Z470⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5650,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2348,Z6846,Z2348,Z2348⟩,⟨Z3188,(R (R Z7612 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u94 Z705 94),(R Z4989 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1787,(R Z5821 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R (R Z5329 u86 86) u96 96),Z1027,Z1027⟩,⟨Z1975,Z6404,Z1975,Z1975⟩,⟨(R u127 Z2841 127),(R Z7160 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1326 94),(R Z5462 u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2238,(R (R Z6724 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3051 127),Z7281,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4852 u96 96) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1533 94),(R Z5723 u96 96),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2367,(R Z6875 u116 116),Z2367,Z2367⟩,⟨(R u94 Z3218 94),(R Z7649 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5018 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,Z5918,Z1822,Z1822⟩,⟨(R u113 (R u83 Z2633 83) 113),(R (R Z7021 u40 40) u104 104),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3417,(R (R Z7823 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,Z3718,Z174,Z174⟩,⟨(R Z1153 u24 24),(R (R Z5352 u86 86) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z6476,Z2096,Z2096⟩,⟨(R u88 Z2900 88),(R Z7199 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z354,(R Z4116 u76 76),Z354,Z354⟩,⟨(R u83 Z1375 83),(R Z5532 u96 96),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u48 Z2259 48),Z6751,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3096,(R (R Z7427 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z577,(R Z4919 u76 76),Z577,Z577⟩,⟨(R Z1629 u30 30),(R Z5750 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6904,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3250 127),Z7678,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5042 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1868 u116 116),Z6024,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2706 49),Z7044,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R Z7841 u116 116),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R Z7850 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z5050 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u113 Z2727 113),(R Z7050 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3733,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R (R Z5365 u86 86) u96 96),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2121,Z6540,Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z7218,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4380 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u83 Z1387 83),(R Z5540 u96 96),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2276,(R (R Z6757 u40 40) u104 104),Z2276,Z2276⟩,⟨Z3109,(R (R Z7446 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z587,(R (R (R Z4941 u76 76) u86 86) u96 96),Z587,Z587⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5755,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7686 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R u20 Z875 20),(R Z5139 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,⟨Z2767,Z7106,Z2767,Z2767⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1274,(R Z5384 u86 86),Z1274,Z1274⟩,⟨Z2145,Z6612,Z2145,Z2145⟩,⟨Z2988,Z7249,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),(R Z4564 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1409 20),(R Z5598 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2330,Z6817,Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z7483 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4970 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1759 u106 106),Z5787,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2534 113),Z6972,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7757,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u83 (R Z967 u81 81) 83) u84 84),(R Z5172 u106 106),(R (R u83 (R Z967 u81 81) 83) u84 84),(R (R u83 (R Z967 u81 81) 83) u84 84)⟩,⟨Z1958,Z6220,Z1958,Z1958⟩,⟨(R Z2802 u86 86),Z7141,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z284,Z3831,Z284,Z284⟩,⟨(R Z1309 u30 30),(R Z5407 u86 86),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2214 u47 47),Z6688,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3017 u106 106),(R Z7269 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z480,(R Z4789 u86 86),Z480,Z480⟩,⟨(R Z1471 u30 30),Z5700,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2354,(R (R Z6856 u40 40) u104 104),Z2354,Z2354⟩,⟨(R Z3200 u30 30),(R (R Z7617 u40 40) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z5004 u76 76) u96 96),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1799,(R Z5841 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2573 113),Z7000,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,(R (R Z7797 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3680,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5335 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6428,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2852 127),Z7165,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1331 94),(R Z5481 u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u48 Z2247 48),Z6733,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3063 127),Z7286,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4869 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5730 u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨Z2384,(R Z6882 u116 116),Z2384,Z2384⟩,⟨(R u94 Z3223 94),(R (R Z7660 u40 40) u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5024 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1833,Z5972,Z1833,Z1833⟩,⟨(R u20 Z2654 20),(R Z7028 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3437,(R (R Z7828 u40 40) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R Z5077 u86 86) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨(R u113 Z2738 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5370 u86 86) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2131 u106 106),Z6556,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R Z7224 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4516 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1396 20),Z5554,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6762,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3118 u116 116),(R (R Z7461 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z591,(R (R (R Z4945 u76 76) u86 86) u106 106),Z591,Z591⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5761 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6914 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R Z5143 u96 96),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨Z2774,Z7114,Z2774,Z2774⟩⟩,⟨⟨Z262,Z3799,Z262,Z262⟩,⟨(R Z1286 u81 81),(R Z5389 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2149,(R (R Z6632 u40 40) u104 104),Z2149,Z2149⟩,⟨Z2992,Z7253,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R Z4649 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5605 u96 96),Z1413,Z1413⟩,⟨Z2340,Z6825,Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z7577,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R Z4980 u76 76) u96 96),Z676,Z676⟩,⟨(R Z1763 u106 106),(R Z5797 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2541,Z6977,Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z7762,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z986 20),(R Z5177 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1968,Z6312,Z1968,Z1968⟩,⟨Z2806,(R (R Z7153 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3848,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1319 94),(R Z5417 u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2223,Z6713,Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R (R Z7274 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z484,(R Z4797 u86 86),Z484,Z484⟩,⟨(R u94 Z1481 94),(R Z5712 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2358,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2358,Z2358⟩,⟨(R u94 Z3210 94),(R Z7630 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z715,(R (R Z5009 u76 76) u96 96),Z715,Z715⟩,⟨Z1813,(R Z5846 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2577 113),Z7012,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3378,(R (R Z7801 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3697,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1075 u81 81),(R (R Z5341 u86 86) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2025 u104 104),Z6448,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,(R Z7170 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1338,(R Z5493 u106 106),Z1338,Z1338⟩,⟨Z2252,Z6740,Z2252,Z2252⟩,⟨Z3079,(R Z7291 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z551 79),Z4897,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5735 u96 96) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6891,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z7669 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5029 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1846,Z5996,Z1846,Z1846⟩,⟨(R u20 Z2665 20),(R Z7034 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3460,(R (R Z7832 u40 40) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5087 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1906,Z6096,Z1906,Z1906⟩,⟨(R u113 Z2745 113),Z7095,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R Z5374 u86 86),Z1235,Z1235⟩,⟨Z2137,(R (R Z6576 u40 40) u104 104),Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R Z7231 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4527 u96 96) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1401,Z5561,Z1401,Z1401⟩,⟨Z2300,Z6784,Z2300,Z2300⟩,⟨(R Z3122 u116 116),(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4950 u76 76) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1734,(R Z5771 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6938,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R (R Z7749 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z915 u81 81) u86 86),Z5152,(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z1941,Z6196,Z1941,Z1941⟩,⟨Z2782,(R (R Z7130 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z269,Z3816,Z269,Z269⟩,⟨Z1291,(R (R Z5397 u86 86) u106 106),Z1291,Z1291⟩,⟨Z2153,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2153,Z2153⟩,⟨Z3004,Z7257,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4735 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5623,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2344,(R (R Z6841 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3175,Z7604,Z3175,Z3175⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4984 u76 76) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1782,Z5810,Z1782,Z1782⟩,⟨(R u49 Z2545 49),Z6981,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R Z7766 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z5320 u86 86) u106 106),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z1972 u104 104),Z6336,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7157 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3860,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1323,(R Z5447 u106 106),Z1323,Z1323⟩,⟨Z2231,Z6721,Z2231,Z2231⟩,⟨(R u127 Z3045 127),Z7278,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4824,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1492,(R (R Z5718 u96 96) u106 106),Z1492,Z1492⟩,⟨(R u48 Z2362 48),Z6872,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3214,Z7646,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5014 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨(R u49 Z2596 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R (R Z7819 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3706,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1095,(R Z5346 u86 86),Z1095,Z1095⟩,⟨Z2083,(R (R Z6468 u40 40) u104 104),Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),Z7194,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4084 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1366 u19 19),(R Z5514 u106 106),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2256,Z6746,Z2256,Z2256⟩,⟨Z3091,Z7422,Z3091,Z3091⟩⟩,⟨⟨(R Z562 u76 76),(R Z4912 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5741 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6899,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7673,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5039 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6008,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2700,Z7040,Z2700,Z2700⟩,⟨Z3488,(R Z7837 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1918,Z6124,Z1918,Z1918⟩,⟨Z2757,Z7101,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,(R Z5380 u86 86),Z1262,Z1262⟩,⟨Z2141,Z6596,Z2141,Z2141⟩,⟨Z2977,(R Z7235 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z4544 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1405 20),(R Z5571 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2326,Z6810,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z7476 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4964 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1750,Z5780,Z1750,Z1750⟩,⟨(R u113 Z2528 113),Z6961,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u83 Z963 83),(R Z5158 u106 106),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R Z1948 u40 40),(R (R Z6206 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2793,(R Z7134 u116 116),Z2793,Z2793⟩⟩,⟨⟨Z273,Z3827,Z273,Z273⟩,⟨Z1302,(R (R Z5402 u86 86) u106 106),Z1302,Z1302⟩,⟨Z2158,Z6660,Z2158,Z2158⟩,⟨Z3013,Z7263,Z3013,Z3013⟩⟩,⟨⟨Z471,(R (R Z4744 u76 76) u106 106),Z471,Z471⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5656 u96 96) u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2349 48),Z6847,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3189,(R (R Z7613 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z706,(R (R Z4991 u76 76) u96 96),Z706,Z706⟩,⟨Z1789,(R Z5822 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2549 49),Z6995,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R Z7780 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3670,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1046,(R Z5330 u86 86),Z1046,Z1046⟩,⟨(R Z1976 u104 104),Z6412,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2846 127),Z7161,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1327 94),(R Z5463 u96 96),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2240,Z6727,Z2240,Z2240⟩,⟨(R u127 Z3056 127),Z7282,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4857 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1536 94),(R Z5724 u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2368,Z6876,Z2368,Z2368⟩,⟨(R u94 Z3219 94),Z7650,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5019 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1826,Z5946,Z1826,Z1826⟩,⟨(R u113 Z2634 113),Z7022,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z180,Z3719,Z180,Z180⟩,⟨(R (R Z1154 u19 19) u24 24),(R (R Z5356 u86 86) u106 106),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2104,Z6480,Z2104,Z2104⟩,⟨(R (R Z2906 u104 104) u116 116),Z7200,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z364,(R Z4148 u96 96),Z364,Z364⟩,⟨(R u83 Z1376 83),(R Z5533 u96 96),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u48 Z2260 48),Z6752,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3097,Z7429,Z3097,Z3097⟩⟩,⟨⟨Z579,(R Z4920 u76 76),Z579,Z579⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5751 u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6905,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3251 127),(R Z7679 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5044 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6028,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R (R Z7046 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z7843 u116 116),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32719 ok32719)
