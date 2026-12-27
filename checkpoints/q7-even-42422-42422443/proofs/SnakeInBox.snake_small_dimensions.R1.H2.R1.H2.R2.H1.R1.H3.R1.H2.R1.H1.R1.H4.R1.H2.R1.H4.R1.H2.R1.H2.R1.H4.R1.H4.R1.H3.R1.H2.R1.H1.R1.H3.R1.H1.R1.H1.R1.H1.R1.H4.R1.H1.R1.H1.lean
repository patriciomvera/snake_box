import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s20055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 891789696731217932) (lf 57349) (lf 57349)) (node (lf 495422350444281870) (lf 107764756643908) (lf 495422350444281870) (lf 495422350444281870)) (lf 7852564549) (lf 138548129792016)) (node (node (lf 1946296333) (lf 1044916484390125588) (lf 1946296333) (lf 1946296333)) (lf 7010609527555859234970) (lf 7449731119) (lf 945830694914506760)) (node (node (lf 450583) (lf 108864268189732) (lf 450583) (lf 450583)) (lf 12396716473473078771728) (lf 16980599019) (lf 860285396771553322)) (node (node (lf 10805813393) (lf 107764488110128) (lf 10805813393) (lf 10805813393)) (lf 51133398278219) (lf 3293449) (lf 828739306377019400))) (node (node (node (lf 4630618117) (lf 101164465389580) (lf 4630618117) (lf 4630618117)) (node (lf 925745) (lf 8117513256112264724548) (lf 925745) (lf 925745)) (lf 15638257831) (lf 131952670539816)) (node (node (lf 13892722831) (lf 1098981673104474132) (lf 13892722831) (lf 13892722831)) (lf 178127595274309) (lf 508967238281003056) (lf 909804096918732812)) (node (node (lf 12550643867) (lf 1044950569250865188) (lf 12550643867) (lf 12550643867)) (lf 1089988771796639890) (lf 139105067180221) (lf 129755190755376)) (node (node (lf 1035927981531660455) (lf 129754989428784) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68725987057749) (lf 3293511) (lf 945830694041714696))) (node (node (node (lf 10134560903) (lf 891816089708183564) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 128108541542568) (lf 123157785346106)) (node (node (lf 720655664502898824) (lf 103365233393700) (lf 720655664502898824) (lf 720655664502898824)) (lf 118211393151111) (lf 16443662515) (lf 891794096455729172)) (node (node (lf 121508719730843) (lf 101166478655530) (lf 121508719730843) (lf 121508719730843)) (lf 16443416787) (lf 9335178535360133824700) (lf 134153036005471)) (node (node (lf 101716168335497) (lf 120952453726256) (lf 101716168335497) (lf 101716168335497)) (lf 1135028616763703452) (lf 3244381) (lf 1062924286098276360))) (node (node (node (lf 92368171745412) (lf 101165002162196) (lf 92368171745412) (lf 92368171745412)) (lf 12416630952) (lf 15772246187) (lf 116562057658446)) (node (node (lf 14161240211) (lf 5369102372) (lf 14161240211) (lf 14161240211)) (lf 1695823) (lf 134706416615636) (lf 108864469516324)) (node (node (lf 8117414157133615890572) (lf 103365502173226) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 531476438915268630) (lf 1827007) (lf 945866978798223434)) (node (node (lf 1053944579064422538) (lf 990889780731052082) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 876647) (lf 6420223621556246741008) (lf 9003074032256896827400)))) (node (node (node (node (lf 1138821) (lf 1044912086343516172) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 108864268271686) (lf 131403384971407) (lf 131403384971407)) (lf 15638241477) (lf 123154966773776)) (node (node (lf 702640716170477700) (lf 801722102901522452) (lf 702640716170477700) (lf 702640716170477700)) (lf 9224227823600260169882) (lf 16175194287) (lf 1062924286098661384)) (node (node (lf 14429642899) (lf 120958896275492) (lf 14429642899) (lf 14429642899)) (lf 12470512451469814947858) (lf 16846315707) (lf 1098971775352168490)) (node (node (lf 335909) (lf 115461069619248) (lf 335909) (lf 335909)) (lf 138003407855819) (lf 3309863) (lf 666607514057605128))) (node (node (node (lf 9463472261) (lf 909804095509233676) (lf 9463472261) (lf 9463472261)) (node (lf 102816619585683) (lf 1098993765584617552) (lf 102816619585683) (lf 102816619585683)) (lf 16577781927) (lf 8855364989270316662824)) (node (node (lf 13892706439) (lf 945837291111841812) (lf 13892706439) (lf 13892706439)) (lf 125908377182341) (lf 1153054011731837160) (lf 1098983321835044876)) (node (node (lf 12550627467) (lf 1099008059235991588) (lf 12550627467) (lf 12550627467)) (lf 51132995625029) (lf 141304224719037) (lf 105015978377266)) (node (node (lf 1384489) (lf 990899676335603760) (lf 1384489) (lf 1384489)) (lf 12839366271999406669852) (lf 3244363) (lf 747672308155727880))) (node (node (node (lf 13355835527) (lf 1062952875548573708) (lf 13355835527) (lf 13355835527)) (lf 101717107957911) (lf 7315742795) (lf 1736788)) (node (node (lf 87970662154376) (lf 101166478606372) (lf 87970662154376) (lf 87970662154376)) (lf 126458200121478) (lf 16846315699) (lf 1062954525352886292)) (node (node (lf 103914654638221) (lf 909820588183650346) (lf 103914654638221) (lf 103914654638221)) (lf 14832804037) (lf 67078129041502) (lf 990899676537126980)) (node (node (lf 101166412513416) (lf 990907372917112880) (lf 101166412513416) (lf 101166412513416)) (lf 778319) (lf 3309923) (lf 101164197216264))) (node (node (node (lf 5033271307) (lf 1062930883167944724) (lf 5033271307) (lf 5033271307)) (lf 12416630952) (lf 13429788193594314408036) (lf 123159530176596)) (node (node (lf 237589) (lf 129749620228132) (lf 237589) (lf 237589)) (lf 1071978770998051014) (lf 974903) (lf 115461539381284)) (node (node (lf 1319067) (lf 8707755008982864412714) (lf 1319067) (lf 1319067)) (lf 16577650887) (lf 17248952545) (lf 120959097602128)) (node (node (lf 2885984269) (lf 107764757495876) (lf 2885984269) (lf 2885984269)) (lf 1990885) (lf 7895963147455695224848) (lf 6567707499954620760076)))) (node (node (node (node (lf 1204363) (lf 8707610877302113878028) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 1062960575351193674) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1099008067021611204) (lf 131951865233436)) (node (node (lf 85771370446980) (lf 882806691967041556) (lf 85771370446980) (lf 85771370446980)) (lf 138551150198940) (lf 16040911023) (lf 76972189581324)) (node (node (lf 963870385950048390) (lf 1062957271447273508) (lf 963870385950048390) (lf 963870385950048390)) (lf 133605092925651) (lf 2072701) (lf 108858027065392)) (node (node (lf 10847144912192706764806) (lf 134152767569968) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 9224371956933029675162) (lf 3195205) (lf 7748299118475156291592))) (node (node (node (lf 13221601413) (lf 1062926485121531916) (lf 13221601413) (lf 13221601413)) (node (lf 133053390700723) (lf 9003074078436385194076) (lf 133053390700723) (lf 133053390700723)) (lf 7584161893) (lf 131953073193006)) (node (node (lf 26939175837705) (lf 8117513229723985657876) (lf 26939175837705) (lf 26939175837705)) (lf 125358554259588) (lf 140753663541480) (lf 860280997248581652)) (node (node (lf 51129237020685) (lf 103365233475622) (lf 51129237020685) (lf 51129237020685)) (lf 46734814781461) (lf 139104664527069) (lf 1098976173398679602)) (node (node (lf 26940786663433) (lf 108857020432432) (lf 26940786663433) (lf 26940786663433)) (lf 139103053766869) (lf 3260753) (lf 765686706665242632))) (node (node (node (lf 7305658333200028598407) (lf 8707754992490189996044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 135802102669463) (lf 16040960235) (lf 1966192)) (node (node (lf 5570453523) (lf 93463857414180) (lf 5570453523) (lf 5570453523)) (lf 1486246156383641610) (lf 8389566549) (lf 105014769303588)) (node (node (lf 121506572181645) (lf 1062942977795948586) (lf 121506572181645) (lf 121506572181645)) (lf 14295802005) (lf 2105535) (lf 1062957271447494724)) (node (node (lf 1400875) (lf 1098999263142838320) (lf 1400875) (lf 1400875)) (lf 1827023) (lf 3195245) (lf 1044938476770623496))) (node (node (node (lf 11476770955) (lf 801722100888240148) (lf 11476770955) (lf 11476770955)) (lf 103916399648923) (lf 1135039063399416036) (lf 138553095848026)) (node (node (lf 117108525670533) (lf 97861903990820) (lf 117108525670533) (lf 117108525670533)) (lf 8781650092016033906830) (lf 16577781975) (lf 127556167467044)) (node (node (lf 1269911) (lf 101167015542832) (lf 1269911) (lf 1269911)) (lf 15101255893) (lf 3219847) (lf 1044956066809110620)) (node (node (lf 7315267621) (lf 127555966795880) (lf 7315267621) (lf 7315267621)) (lf 133056612319460) (lf 95667175669776) (lf 7748299120674179547148)))) (node (node (node (node (lf 1409359877) (lf 765688907835981836) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688721) (lf 134153036005456) (lf 62125695688721) (lf 62125695688721)) (lf 6912794663) (lf 8855392004271011168284)) (node (node (lf 5301985295) (lf 882808890990297108) (lf 5301985295) (lf 5301985295)) (lf 1564859) (lf 62129722695761) (lf 882810539720867852)) (node (node (lf 6107144219) (lf 127550328799268) (lf 6107144219) (lf 6107144219)) (lf 133604958691475) (lf 139105067245805) (lf 115455096930352)) (node (node (lf 100616656707719) (lf 12617121840) (lf 100616656707719) (lf 100616656707719)) (lf 68725987057755) (lf 3342661) (lf 74770012209160))) (node (node (node (lf 2617319431) (lf 103366442188812) (lf 2617319431) (lf 2617319431)) (lf 3422855189) (lf 132506789388457) (lf 1490998)) (node (node (lf 360314359609671692) (lf 9003056024455457079316) (lf 360314359609671692) (lf 360314359609671692)) (lf 1468220762757849094) (lf 7718199347) (lf 105015978131476)) (node (node (lf 103914386186389) (lf 1062940778772693030) (lf 103914386186389) (lf 103914386186389)) (lf 64327672045589) (lf 9445872513900345131228) (lf 107764958855236)) (node (node (lf 57727649128485) (lf 1044946171204288560) (lf 57727649128485) (lf 57727649128485)) (lf 123709890928797) (lf 3195219) (lf 103363220209672))) (node (node (node (lf 92918464454791) (lf 9002956940865608237068) (lf 92918464454791) (lf 92918464454791)) (lf 9076653869361651925158) (lf 16040943819) (lf 131955757547606)) (node (node (lf 14161191059) (lf 12616859684) (lf 14161191059) (lf 14161191059)) (lf 119860593516682) (lf 139104664461525) (lf 12819300388)) (node (node (lf 8117288054694580748428) (lf 1062950678538584106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 134704470204565) (lf 2023663) (lf 990900776048754758)) (node (node (lf 102266259726474) (lf 103366442500146) (lf 102266259726474) (lf 102266259726474)) (lf 6510329936) (lf 3187075) (lf 990866690986868744))) (node (node (node (lf 11476885643) (lf 891794094777827348) (lf 11476885643) (lf 11476885643)) (lf 138001394393243) (lf 138554573168868) (lf 74773166325768)) (node (node (lf 116558232961156) (lf 127555697704996) (lf 116558232961156) (lf 116558232961156)) (lf 62128917192721) (lf 966760) (lf 134153237332004)) (node (node (lf 1237135) (lf 1044932977064558640) (lf 1237135) (lf 1237135)) (lf 1753300) (lf 3350935) (lf 1099008064269221996)) (node (node (lf 59376849469452) (lf 1098986073566904388) (lf 59376849469452) (lf 59376849469452)) (lf 7047258181) (lf 1179664) (lf 765688905285795852))))) (node (node (node (node (node (lf 90117) (lf 76971182948364) (lf 90117) (lf 90117)) (node (lf 495422350444249102) (lf 1044942878306795588) (lf 495422350444249102) (lf 495422350444249102)) (lf 6778560549) (lf 113259361976336)) (node (node (lf 9887580933094851559428) (lf 1062930883168043028) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 9224227824150620029098) (lf 16175194347) (lf 990866691188293640)) (node (node (lf 712727) (lf 111063291478052) (lf 712727) (lf 712727)) (lf 1513271053890756624) (lf 16980599003) (lf 105015709876266)) (node (node (lf 15100813469) (lf 108863999754288) (lf 15100813469) (lf 15100813469)) (lf 121510733439179) (lf 3326217) (lf 846753704886501384))) (node (node (node (lf 2483200005) (lf 103363488645132) (lf 2483200005) (lf 2483200005)) (node (lf 7583703057) (lf 9002956971651933814852) (lf 7583703057) (lf 7583703057)) (lf 16040911047) (lf 138549740404776)) (node (node (lf 11745222795) (lf 7748515297854340235284) (lf 11745222795) (lf 11745222795)) (lf 178127595151364) (lf 508967238280806448) (lf 945832893937762316)) (node (node (lf 14698127515) (lf 1062970465587003428) (lf 14698127515) (lf 14698127515)) (lf 1089990970819895442) (lf 139105067049149) (lf 129749620613168)) (node (node (lf 1035923583082487942) (lf 134153036005424) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 53332555767837) (lf 3342663) (lf 1044909887320260616))) (node (node (node (lf 11208302727) (lf 909830488217698316) (lf 11208302727) (lf 11208302727)) (lf 64874877435926) (lf 131957033582760) (lf 138550948364346)) (node (node (lf 79724123619464) (lf 1044926379994693668) (lf 79724123619464) (lf 79724123619464)) (lf 126458200178887) (lf 16577880275) (lf 909808494965243924)) (node (node (lf 88521223348365) (lf 103365501911082) (lf 88521223348365) (lf 88521223348365)) (lf 14295916693) (lf 9445872510601273245884) (lf 891820484734795844)) (node (node (lf 128105521160359) (lf 127550328799280) (lf 128105521160359) (lf 128105521160359)) (lf 794719) (lf 3277149) (lf 1098953083654111240))) (node (node (node (lf 92368641532038) (lf 103364025417748) (lf 92368641532038) (lf 92368641532038)) (lf 12416630952) (lf 9224444023324234301610) (lf 131955220676686)) (node (node (lf 14161436819) (lf 115454224236580) (lf 14161436819) (lf 14161436819)) (lf 44535523139655) (lf 138554908639444) (lf 108858027065380)) (node (node (lf 221207) (lf 1044938479052324906) (lf 221207) (lf 221207)) (lf 14430134471) (lf 9445859000902036996286) (lf 990902975072010314)) (node (node (lf 3288686629) (lf 1098976173398556722) (lf 3288686629) (lf 3288686629)) (lf 1594336947366314084) (lf 6715371526736136437776) (lf 666609713080860684)))) (node (node (node (node (lf 1204357) (lf 1062926485121433612) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 1044943977818423366) (lf 855780147877691534) (lf 855780147877691534)) (lf 16443613413) (lf 138548129792016)) (node (node (lf 702640716170477700) (lf 8560090972305744085012) (lf 702640716170477700) (lf 702640716170477700)) (lf 139100906021021) (lf 16040943823) (lf 860268902083624972)) (node (node (lf 12282159239) (lf 127555966140452) (lf 12282159239) (lf 12282159239)) (lf 12470512453668838203410) (lf 16846250203) (lf 105015306240048)) (node (node (lf 1368103) (lf 120958627840048) (lf 1368103) (lf 1368103)) (lf 120410684874907) (lf 3326247) (lf 666607514862911496))) (node (node (node (lf 10000343173) (lf 76971183046668) (lf 10000343173) (lf 10000343173)) (node (lf 133603213631667) (lf 1098999263142838352) (lf 133603213631667) (lf 133603213631667)) (lf 15503777959) (lf 8855446054063609479208)) (node (node (lf 13892968591) (lf 990873288056635412) (lf 13892968591) (lf 13892968591)) (lf 15302557893) (lf 1153054011731837160) (lf 1098955282677751820)) (node (node (lf 14698111115) (lf 765703199339659302) (lf 14698111115) (lf 14698111115)) (lf 64327672045651) (lf 141304224653533) (lf 882803389875388466)) (node (node (lf 26940786663461) (lf 1044942872669356080) (lf 26940786663461) (lf 26940786663461)) (lf 123709890978005) (lf 3178833) (lf 828753600028393480))) (node (node (node (lf 11208417415) (lf 1098981672567603212) (lf 11208417415) (lf 11208417415)) (lf 135802102669491) (lf 7315742763) (lf 1753174)) (node (node (lf 1204243) (lf 103365501861924) (lf 1204243) (lf 1204243)) (lf 1035945575865442438) (lf 16309182643) (lf 1062930883168428052)) (node (node (lf 121506840682637) (lf 93463857463338) (lf 121506840682637) (lf 121506840682637)) (lf 16443482325) (lf 2105595) (lf 1044942878508122180)) (node (node (lf 127555698237606) (lf 1062964968028782640) (lf 127555698237606) (lf 127555698237606)) (lf 1843423) (lf 3178857) (lf 1044936277747367944))) (node (node (node (lf 5033517067) (lf 747678905225494548) (lf 5033517067) (lf 5033517067)) (lf 1515688) (lf 139104396091627) (lf 131955623329876)) (node (node (lf 696341) (lf 134148203610148) (lf 696341) (lf 696341)) (lf 999912930287337614) (lf 7986667575) (lf 115455096930340)) (node (node (lf 1319063) (lf 1062942977796210730) (lf 1319063) (lf 1319063)) (lf 14430036119) (lf 141304157569248) (lf 990907373118521426)) (node (node (lf 7315218469) (lf 12617973840) (lf 7315218469) (lf 7315218469)) (lf 1925351) (lf 8264898028930557345808) (lf 846758103201513484)))) (node (node (node (node (lf 80273610948740) (lf 765688905688498188) (lf 80273610948740) (lf 80273610948740)) (node (lf 8781505959233624260750) (lf 120958896275536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1892455) (lf 119857237147676)) (node (node (lf 85771571798148) (lf 101165002522644) (lf 85771571798148) (lf 85771571798148)) (lf 138551150198940) (lf 16040714415) (lf 105012756086796)) (node (node (lf 180244) (lf 1062958370958917668) (lf 180244) (lf 180244)) (lf 118211795902611) (lf 68727329366109) (lf 111057050353712)) (node (node (lf 100617059377319) (lf 107764756545584) (lf 100617059377319) (lf 100617059377319)) (lf 9224371956933029609626) (lf 3227973) (lf 9002677715489687502856))) (node (node (node (lf 13221666949) (lf 1098955282677366796) (lf 13221666949) (lf 13221666949)) (lf 133053122240658) (lf 7584161833) (lf 138550143057966)) (node (node (lf 44531361882121) (lf 9002956945263654748180) (lf 44531361882121) (lf 44531361882121)) (lf 125358554259588) (lf 140753663525096) (lf 105013292957716)) (node (node (lf 15944663597068) (lf 891803990382477350) (lf 15944663597068) (lf 15944663597068)) (lf 64327135158293) (lf 139104664527037) (lf 12819333304)) (node (node (lf 57727649128487) (lf 1044943972181000240) (lf 57727649128487) (lf 57727649128487)) (lf 121510733455517) (lf 3293521) (lf 846770197561163784))) (node (node (node (lf 1122313) (lf 990868890010124300) (lf 1122313) (lf 1122313)) (lf 100617327796375) (lf 16846266603) (lf 2064508)) (node (node (lf 10134659219) (lf 1062942977795899428) (lf 10134659219) (lf 10134659219)) (lf 129207314800843) (lf 1024117) (lf 12818186276)) (node (node (lf 121508719730837) (lf 1098971775351783466) (lf 121508719730837) (lf 121508719730837)) (lf 16443416725) (lf 2056439) (lf 1098986069003329604)) (node (node (lf 3959808043) (lf 1062977062656868400) (lf 3959808043) (lf 3959808043)) (lf 1843297) (lf 3244397) (lf 1062952875280138248))) (node (node (node (lf 13624254603) (lf 101165002260500) (lf 13624254603) (lf 13624254603)) (lf 138001394393267) (lf 131957302051044) (lf 138553498501216)) (node (node (lf 85771907383428) (lf 1044932977064558628) (lf 85771907383428) (lf 85771907383428)) (lf 62128917192783) (lf 16577781943) (lf 127550328922148)) (node (node (lf 1269903) (lf 103366038798384) (lf 1269903) (lf 1269903)) (lf 15034138836) (lf 3227907) (lf 1062970465587028060)) (node (node (lf 7315267597) (lf 129754990051436) (lf 7315267597) (lf 7315267597)) (lf 1876069) (lf 8855220860888101011472) (lf 8707529812508821061644)))) (node (node (node (node (lf 2483101701) (lf 8707628891700623392780) (lf 2483101701) (lf 2483101701)) (node (lf 401449) (lf 1098999267974873180) (lf 401449) (lf 401449)) (lf 16040927463) (lf 95668786282536)) (node (node (lf 9731956875) (lf 103364025778196) (lf 9731956875) (lf 9731956875)) (lf 1564855) (lf 62129722695729) (lf 882782499154460684)) (node (node (lf 6107389979) (lf 129749620490276) (lf 6107389979) (lf 6107389979)) (lf 133605361377491) (lf 139105067245789) (lf 120952655151152)) (node (node (lf 127005875314855) (lf 115461338054704) (lf 127005875314855) (lf 127005875314855)) (lf 53332555816989) (lf 3162439) (lf 801715503818375176))) (node (node (node (lf 4764803079) (lf 101164465651724) (lf 4764803079) (lf 4764803079)) (lf 7852154917) (lf 131957033582820) (lf 131953610063926)) (node (node (lf 79724190736521) (lf 9003074038853966594068) (lf 79724190736521) (lf 79724190736521)) (lf 1468229558850871302) (lf 16577896691) (lf 882810540257738772)) (node (node (lf 121506572230805) (lf 1098969576328527910) (lf 121506572230805) (lf 121506572230805)) (lf 64327135043605) (lf 9445872513900345131196) (lf 107764756766788)) (node (node (lf 57727112224777) (lf 1062960569982206000) (lf 57727112224777) (lf 57727112224777)) (lf 139103322218653) (lf 3227987) (lf 74772159791112))) (node (node (node (lf 92918464454789) (lf 8707908114877520871436) (lf 92918464454789) (lf 92918464454789)) (lf 9076653869361651925142) (lf 16040943787) (lf 131956025983066)) (node (node (lf 12013723795) (lf 107756703318052) (lf 12013723795) (lf 12013723795)) (lf 128656686538890) (lf 1135041812513980628) (lf 12819333156)) (node (node (lf 8117414157133615939732) (lf 882808892466692138) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9003002017000365523092) (lf 2023615) (lf 1044943972181205062)) (node (node (lf 128655344124075) (lf 101167015788594) (lf 128655344124075) (lf 128655344124075)) (lf 17248821469) (lf 3219847) (lf 1098953083654373384))) (node (node (node (lf 13624369291) (lf 81369229557780) (lf 13624369291) (lf 13624369291)) (lf 102816351084699) (lf 1957999) (lf 860280996443275272)) (node (node (lf 954848892909928580) (lf 129754720993316) (lf 954848892909928580) (lf 954848892909928580)) (lf 1513271053890756686) (lf 950376) (lf 134148203995172)) (node (node (lf 1564823) (lf 1062947375842476080) (lf 1564823) (lf 1564823)) (lf 1835222) (lf 3178761) (lf 1099008059235991647)) (node (node (lf 59376446767116) (lf 120958627840080) (lf 59376446767116) (lf 59376446767116)) (lf 7047258149) (lf 113259361976336) (lf 76969035464716))))) (node (node (node (node (node (lf 1161938600137375748) (lf 945832893064970252) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 96218744414351) (lf 1062957276816310340) (lf 96218744414351) (lf 96218744414351)) (lf 15906709733) (lf 116557896908816)) (node (node (lf 86321394720907) (lf 1098959680723877908) (lf 86321394720907) (lf 86321394720907)) (lf 9224227824150620029082) (lf 16175194343) (lf 1044909887320743944)) (node (node (lf 5838921751) (lf 12617121828) (lf 5838921751) (lf 5838921751)) (lf 1728595) (lf 16980598971) (lf 1062942977796333610)) (node (node (lf 15100813457) (lf 111063023042608) (lf 15100813457) (lf 15100813457)) (lf 138003542139083) (lf 3326221) (lf 8117197971152999383048))) (node (node (node (lf 4630683653) (lf 882782497342357516) (lf 4630683653) (lf 4630683653)) (node (lf 63225610002451) (lf 9003002007648207601732) (lf 63225610002451) (lf 63225610002451)) (lf 16040911015) (lf 131952670539816)) (node (node (lf 13892706443) (lf 8117450179329202356244) (lf 13892706443) (lf 13892706443)) (lf 1459221260487139332) (lf 132507192107241) (lf 1044912086343999500)) (node (node (lf 12550627475) (lf 1062977062656868388) (lf 12550627475) (lf 12550627475)) (lf 1089990970954113170) (lf 141304224719085) (lf 134153237332016)) (node (node (lf 1035927981128999046) (lf 107757508788272) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 68725987057693) (lf 3162443) (lf 1062924286098178056))) (node (node (node (lf 13355786375) (lf 103363488907276) (lf 13355786375) (lf 13355786375)) (lf 64874877337622) (lf 131957033566376) (lf 8043735281518988918842)) (node (node (lf 87970662170764) (lf 1062940778772611108) (lf 87970662170764) (lf 87970662170764)) (lf 117661570228358) (lf 16577880243) (lf 990873288258060308)) (node (node (lf 103914654638229) (lf 882798990016774186) (lf 103914654638229) (lf 103914654638229)) (lf 121510330785941) (lf 1007735) (lf 909834883244310596)) (node (node (lf 128104447402121) (lf 129749620490288) (lf 128104447402121) (lf 128104447402121)) (lf 778331) (lf 3318163) (lf 9002812823478508863496))) (node (node (node (lf 92368641532036) (lf 81369229459476) (lf 92368641532036) (lf 92368641532036)) (lf 1515702) (lf 1941613) (lf 117661971955796)) (node (node (lf 7748434236364146507923) (lf 120952453464100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 131405532717255) (lf 2023543) (lf 111063492804644)) (node (node (lf 778263) (lf 1062952877561839658) (lf 778263) (lf 778263)) (lf 16577650899) (lf 17249050865) (lf 1044946171204460618)) (node (node (lf 3288686605) (lf 9003056040948131495986) (lf 3288686605) (lf 3288686605)) (lf 1892581) (lf 92368640737296) (lf 6272559594774731063308)))) (node (node (node (node (lf 1138823) (lf 1098955282677268492) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 1062958376327938118) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15906676933) (lf 8855391997673941401616)) (node (node (lf 79174300680324) (lf 8707664924895688933396) (lf 79174300680324) (lf 79174300680324)) (lf 12685099164) (lf 16040943791) (lf 666609717040283660)) (node (node (lf 14429642887) (lf 129754989428772) (lf 14429642887) (lf 14429642887)) (lf 12470512453668972421138) (lf 16846250171) (lf 12819300400)) (node (node (lf 10846928735012546469894) (lf 127555697705008) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9224371956933029675210) (lf 3350935) (lf 6567707497755597504520))) (node (node (node (lf 13221568645) (lf 990868890009862156) (lf 13221568645) (lf 13221568645)) (node (lf 133603213598867) (lf 1099008059235991632) (lf 133603213598867) (lf 133603213598867)) (lf 9076870068535266164902) (lf 1425454)) (node (node (lf 7600842263877932630150) (lf 1062930883168305172) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 14228693124) (lf 132507124990184) (lf 105013292859412)) (node (node (lf 14698373275) (lf 846770199574429734) (lf 14698373275) (lf 14698373275)) (lf 51132995624981) (lf 141304224653501) (lf 1062954527366152242)) (node (node (lf 22542605918217) (lf 1062957271447273520) (lf 22542605918217) (lf 22542605918217)) (lf 139103322218715) (lf 3211601) (lf 8560036922513145774088))) (node (node (node (lf 13355901063) (lf 7748515293456293724172) (lf 13355901063) (lf 13355901063)) (lf 101717107859607) (lf 8255266859) (lf 1785946)) (node (node (lf 3422724115) (lf 882798990016725028) (lf 3422724115) (lf 3422724115)) (lf 1486246157188972619) (lf 9224480056519836713138) (lf 1098983322371915796)) (node (node (lf 121508719763613) (lf 990885382684278826) (lf 121508719763613) (lf 121508719763613)) (lf 14832803989) (lf 2105591) (lf 1044942872669577284)) (node (node (lf 127554691580040) (lf 1098993765584617520) (lf 127554691580040) (lf 127554691580040)) (lf 1827035) (lf 3211625) (lf 882808890184990728))) (node (node (node (lf 9597722763) (lf 765693303735009300) (lf 9597722763) (lf 9597722763)) (lf 67074169061402) (lf 139104396091621) (lf 119861129461846)) (node (node (lf 5704491029) (lf 101167015542820) (lf 5704491029) (lf 5704491029)) (lf 1071978770998050958) (lf 16577880279) (lf 120959097602084)) (node (node (lf 1319055) (lf 8707908131370195288106) (lf 1319055) (lf 1319055)) (lf 16577650839) (lf 3162371) (lf 1044950569250971730)) (node (node (lf 7315218445) (lf 115461338890322) (lf 7315218445) (lf 7315218445)) (lf 1990887) (lf 8855193839290336739344) (lf 7231790286609372577804)))) (node (node (node (node (lf 1089541) (lf 828755799320117260) (lf 1089541) (lf 1089541)) (node (lf 401455) (lf 127555966140496) (lf 401455) (lf 401455)) (lf 7047274567) (lf 123155772080156)) (node (node (lf 3154255887) (lf 945857086750343188) (lf 3154255887) (lf 3154255887)) (lf 138551150198940) (lf 8855513644349823500462) (lf 76972189679628)) (node (node (lf 180232) (lf 115454224498724) (lf 180232) (lf 180232)) (lf 133605361361107) (lf 68727664967788) (lf 12818448432)) (node (node (lf 96218610196615) (lf 108864268189744) (lf 96218610196615) (lf 96218610196615)) (lf 9224371956382669815962) (lf 3260741) (lf 747672307484622856))) (node (node (node (lf 882786900221427845) (lf 846774595876175884) (lf 882786900221427845) (lf 882786900221427845)) (lf 133053390676114) (lf 13282160193960349040680) (lf 8043735274921919152174)) (node (node (lf 44533509398541) (lf 8707854076080038838292) (lf 44533509398541) (lf 44533509398541)) (lf 1630279) (lf 8255348851) (lf 81370236190740)) (node (node (lf 50579481247764) (lf 91264834207782) (lf 50579481247764) (lf 50579481247764)) (lf 64327672045637) (lf 139104664395965) (lf 129755191378028)) (node (node (lf 57727112241161) (lf 1062958370958917680) (lf 57727112241161) (lf 57727112241161)) (lf 139103053766813) (lf 3342673) (lf 8707628889501600137224))) (node (node (node (lf 2751602697) (lf 1062926485121794060) (lf 2751602697) (lf 2751602697)) (lf 135801968320663) (lf 15906726091) (lf 119860995244116)) (node (node (lf 10403094675) (lf 97859890708516) (lf 10403094675) (lf 10403094675)) (lf 120410416439435) (lf 958549) (lf 6375735332)) (node (node (lf 121508719730829) (lf 846774597889441834) (lf 121508719730829) (lf 121508719730829)) (lf 134705007206597) (lf 2056431) (lf 909835982755938374)) (node (node (lf 102816082649227) (lf 1099005860212703280) (lf 102816082649227) (lf 102816082649227)) (lf 6510329948) (lf 3285391) (lf 7748515291257270468616))) (node (node (node (lf 11476787339) (lf 103364025516052) (lf 11476787339) (lf 11476787339)) (lf 103916399583387) (lf 138554573168874) (lf 630578720997998600)) (node (node (lf 954848892909928580) (lf 12617973796) (lf 954848892909928580) (lf 954848892909928580)) (lf 53331750412305) (lf 16577650871) (lf 129755190755364)) (node (node (lf 1564827) (lf 882803388063301680) (lf 1564827) (lf 1564827)) (lf 15034138836) (lf 3260675) (lf 1062977068226936936)) (node (node (lf 7315169293) (lf 134153036562548) (lf 7315169293) (lf 7315169293)) (lf 7315726437) (lf 100065222246416) (lf 9002677717688710758412)))) (node (node (node (node (lf 4630585349) (lf 9002776796880513089548) (lf 4630585349) (lf 4630585349)) (node (lf 7583703081) (lf 1062977068025610344) (lf 7583703081) (lf 7583703081)) (lf 16577798375) (lf 8855220874082240544808)) (node (node (lf 9731956871) (lf 990895282047385620) (lf 9731956871) (lf 9731956871)) (lf 1564847) (lf 62129722499121) (lf 891817738975625228)) (node (node (lf 10537361555) (lf 134148203872292) (lf 10537361555) (lf 10537361555)) (lf 133605092909203) (lf 139105067245757) (lf 127556167467056)) (node (node (lf 100617059360903) (lf 120958896275504) (lf 100617059360903) (lf 100617059360903)) (lf 51133398294557) (lf 3211591) (lf 101164196855816))) (node (node (node (lf 4765048839) (lf 1062950676525318156) (lf 4765048839) (lf 4765048839)) (lf 7852154901) (lf 1080992019110461608) (lf 8855401025763917086774)) (node (node (lf 88520417976457) (lf 91262686642212) (lf 88520417976457) (lf 88520417976457)) (lf 1468229559387742214) (lf 16846332147) (lf 882786897200971796)) (node (node (lf 103914386186381) (lf 1044936279760633894) (lf 103914386186381) (lf 103914386186381)) (lf 14832804051) (lf 9445872513900345000124) (lf 108864470483014)) (node (node (lf 57727649128457) (lf 1098989367538040880) (lf 57727649128457) (lf 57727649128457)) (lf 139103053717661) (lf 3277139) (lf 990866690986606600))) (node (node (node (lf 756683911430455428) (lf 9003074034455920082956) (lf 756683911430455428) (lf 756683911430455428)) (lf 9076653869361651826838) (lf 16846250187) (lf 131956428636256)) (node (node (lf 14161207443) (lf 108856349163556) (lf 14161207443) (lf 14161207443)) (lf 128657491845258) (lf 138554908754148) (lf 107764957872164)) (node (node (lf 8117414157133615939724) (lf 891816091721449514) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1761367) (lf 1958111) (lf 1062958376529264710)) (node (node (lf 128654538793098) (lf 103366039044146) (lf 128654538793098) (lf 128654538793098)) (lf 15101304993) (lf 85771570872336) (lf 9002956938666584981512))) (node (node (node (lf 13624500363) (lf 945837291111579668) (lf 13624500363) (lf 13624500363)) (lf 138001260109995) (lf 7584211023) (lf 891787499385962504)) (node (node (lf 116558702747780) (lf 134152767569956) (lf 116558702747780) (lf 116558702747780)) (lf 1513262256791076880) (lf 8255135803) (lf 105015709843494)) (node (node (lf 1564815) (lf 1098976173398310960) (lf 1564815) (lf 1564815)) (lf 1835220) (lf 3211529) (lf 630578717038575624)) (node (node (lf 1433647) (lf 134152767570000) (lf 1433647) (lf 1433647)) (lf 7315693637) (lf 123154966773776) (lf 101164465291276))))) (node (node (node (node (node (lf 1106053) (lf 990868890009763852) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 1098986073835339844) (lf 131403384971431) (lf 131403384971431)) (lf 16443580645) (lf 119856431841296)) (node (node (lf 86321394720901) (lf 846774596413046804) (lf 86321394720901) (lf 86321394720901)) (lf 9224227824150619963546) (lf 16175194319) (lf 1062954524547579912)) (node (node (lf 12282159251) (lf 115461338054692) (lf 12282159251) (lf 12282159251)) (lf 12470512453668972429395) (lf 16846315739) (lf 1098983323848310826)) (node (node (lf 123156108116112) (lf 12348686384) (lf 123156108116112) (lf 123156108116112)) (lf 121510733373595) (lf 3162407) (lf 9002641686692668473352))) (node (node (node (lf 4630814725) (lf 891789696731316236) (lf 4630814725) (lf 4630814725)) (node (lf 63225878437907) (lf 1062964968028782672) (lf 63225878437907) (lf 63225878437907)) (lf 16577781959) (lf 8265069178910537269288)) (node (node (lf 11745222791) (lf 9002893894868871446548) (lf 11745222791) (lf 11745222791)) (lf 1459221260487139332) (lf 141303419347177) (lf 1062926485121916940)) (node (node (lf 14698111123) (lf 1099005860212703268) (lf 14698111123) (lf 14698111123)) (lf 1744981) (lf 141304224719069) (lf 134148203995184)) (node (node (lf 1035927981531652230) (lf 945863679390810160) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12839492374438441861204) (lf 3195211) (lf 1098953083654012936))) (node (node (node (lf 11208351879) (lf 1044938477039058956) (lf 11208351879) (lf 11208351879)) (lf 101717107957927) (lf 1925227) (lf 1687630)) (node (node (lf 87970662170760) (lf 93461709930532) (lf 87970662170760) (lf 87970662170760)) (lf 126457663250566) (lf 16846315731) (lf 1044916484390510612)) (node (node (lf 121506840682645) (lf 891806189405732906) (lf 121506840682645) (lf 121506840682645)) (lf 134704470319253) (lf 974943) (lf 945863680263340100)) (node (node (lf 128105521160329) (lf 134148203872304) (lf 128105521160329) (lf 128105521160329)) (lf 778327) (lf 3162467) (lf 103366442156040))) (node (node (node (lf 1138699) (lf 1044916484390027284) (lf 1138699) (lf 1138699)) (lf 12416630952) (lf 8389533805) (lf 119860995244116)) (node (node (lf 1220629) (lf 127550328537124) (lf 1220629) (lf 1220629)) (lf 113813078204559) (lf 974935) (lf 111057050353700)) (node (node (lf 51678791516174) (lf 1098981674580869162) (lf 51678791516174) (lf 51678791516174)) (lf 14430134423) (lf 17249050849) (lf 1062960569982378058)) (node (node (lf 7315267627) (lf 9003074055346641010738) (lf 7315267627) (lf 7315267627)) (lf 1925349) (lf 7600815242275805528080) (lf 666609713886167052)))) (node (node (node (node (lf 1204359) (lf 846767998806310924) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 1044946176841678922) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16443547845) (lf 1277980)) (node (node (lf 85771571798154) (lf 103366442254356) (lf 85771571798154) (lf 85771571798154)) (lf 16912982202) (lf 16040911055) (lf 105012755988492)) (node (node (lf 14429905047) (lf 134153036005412) (lf 14429905047) (lf 14429905047)) (lf 120410953392339) (lf 16846119099) (lf 107758515421232)) (node (node (lf 10847144907794660253702) (lf 129754720993328) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8191345281055680184474) (lf 3178821) (lf 7231790284410349322248))) (node (node (node (lf 10000375941) (lf 1044912086343614476) (lf 10000375941) (lf 10000375941)) (node (lf 102266796662930) (lf 9003002015344788996178) (lf 102266796662930) (lf 102266796662930)) (lf 1908841) (lf 123156980039726)) (node (node (lf 1187857) (lf 1098959680724140052) (lf 1187857) (lf 1187857)) (lf 15302434948) (lf 140753663541484) (lf 81370236092436)) (node (node (lf 1286173) (lf 101166210220070) (lf 1286173) (lf 1286173)) (lf 64327135158341) (lf 141304224522429) (lf 1098983324385181746)) (node (node (lf 57727112241189) (lf 1098986069003108400) (lf 57727112241189) (lf 57727112241189)) (lf 123709890977949) (lf 3244369) (lf 8707610875103090622472))) (node (node (node (lf 13356032135) (lf 9002893890470824935436) (lf 13356032135) (lf 13356032135)) (lf 135802102669479) (lf 7181262891) (lf 1835104)) (node (node (lf 5570207763) (lf 891806189405683748) (lf 5570207763) (lf 5570207763)) (lf 1486237360290619402) (lf 2007157) (lf 1098959680724262932)) (node (node (lf 103914386137229) (lf 1044928579018031146) (lf 103914386137229) (lf 103914386137229)) (lf 16443416773) (lf 2105583) (lf 1062957277017636932)) (node (node (lf 127555698237576) (lf 1062970465587003440) (lf 127555698237576) (lf 127555698237576)) (lf 1827031) (lf 3309929) (lf 103363220471816))) (node (node (node (lf 10403029131) (lf 8707628896098669903892) (lf 10403029131) (lf 10403029131)) (lf 103916399648939) (lf 1135039063399416036) (lf 123159932829786)) (node (node (lf 117108525670547) (lf 103366038798372) (lf 117108525670547) (lf 117108525670547)) (lf 1071978770998018190) (lf 16577880247) (lf 120952655151140)) (node (node (lf 1564833) (lf 9003074050948594499626) (lf 1564833) (lf 1564833)) (lf 9076798001593970114710) (lf 3187075) (lf 1062964968028889170)) (node (node (lf 3288637453) (lf 120958897029212) (lf 3288637453) (lf 3288637453)) (lf 1990891) (lf 9297915697060171284496) (lf 666609716033650700)))) (node (node (node (node (lf 872488965) (lf 846770197829599244) (lf 872488965) (lf 872488965)) (node (lf 3288719377) (lf 129754989428816) (lf 3288719377) (lf 3288719377)) (lf 7047274535) (lf 138548935098396)) (node (node (lf 5301739535) (lf 1098979474081218580) (lf 5301739535) (lf 5301739535)) (lf 16912982172) (lf 1974385) (lf 860285394758287372)) (node (node (lf 163848) (lf 120952453726244) (lf 163848) (lf 163848)) (lf 120410819158163) (lf 68727262249052) (lf 6375997488)) (node (node (lf 127005338443943) (lf 111063291478064) (lf 127005338443943) (lf 127005338443943)) (lf 1810525) (lf 3293509) (lf 765686706262540296))) (node (node (node (lf 1105927) (lf 9002812825677532119052) (lf 1105927) (lf 1105927)) (lf 1089973376620322962) (lf 132506789404841) (lf 102266795671606)) (node (node (lf 44533509398537) (lf 9003001981259928535060) (lf 44533509398537) (lf 44533509398537)) (lf 1468229559387799623) (lf 7852679251) (lf 860285395295158292)) (node (node (lf 86322065875085) (lf 1044926379994775590) (lf 86322065875085) (lf 86322065875085)) (lf 51132995510293) (lf 139104127525053) (lf 134153237889140)) (node (node (lf 26940786647049) (lf 1098987168514752560) (lf 26940786647049) (lf 26940786647049)) (lf 139103322218709) (lf 3162451) (lf 101164196954120))) (node (node (node (lf 9740061023700435124228) (lf 1098955282677628940) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7010591510958326464662) (lf 15906726059) (lf 138552693194836)) (node (node (lf 12013707411) (lf 12348424228) (lf 12013707411) (lf 12013707411)) (lf 128657491869899) (lf 139104664576213) (lf 105015306240036)) (node (node (lf 6936696433977169445004) (lf 103366442434602) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 134705007206549) (lf 2056383) (lf 945864779774967878)) (node (node (lf 129205167055019) (lf 1099008059235991600) (lf 129205167055019) (lf 129205167055019)) (lf 53332622934096) (lf 3252619) (lf 9002893888271801679880))) (node (node (node (lf 13624270987) (lf 882786895388868628) (lf 13624270987) (lf 13624270987)) (lf 138001394393259) (lf 138554371817700) (lf 666607518017028104)) (node (node (lf 116558702747794) (lf 12348686372) (lf 116558702747794) (lf 116558702747794)) (lf 62127843434513) (lf 966772) (lf 129749620613156)) (node (node (lf 1826971) (lf 97861903990832) (lf 1826971) (lf 1826971)) (lf 15034138836) (lf 3285391) (lf 1062977062656868447)) (node (node (lf 26391097933836) (lf 945863686236028996) (lf 26391097933836) (lf 26391097933836)) (lf 7852597349) (lf 100065222246416) (lf 747674506507878412)))) (node (node (node (node (lf 2483134469) (lf 801717702841729036) (lf 2483134469) (lf 2483134469)) (node (lf 401425) (lf 1099008064067895404) (lf 401425) (lf 401425)) (lf 15638257863) (lf 1376296)) (node (node (lf 11745239183) (lf 1062952876085444628) (lf 11745239183) (lf 11745239183)) (lf 1613893) (lf 62129454063665) (lf 891789698409218060)) (node (node (lf 10537361547) (lf 990907372917112868) (lf 10537361547) (lf 10537361547)) (lf 1089990970954121427) (lf 139105067180253) (lf 127550328922160)) (node (node (lf 819750800968704134) (lf 127555966140464) (lf 819750800968704134) (lf 819750800968704134)) (lf 68725718605853) (lf 3227975) (lf 103363220111368))) (node (node (node (lf 9597689991) (lf 882808890453426188) (lf 9597689991) (lf 9597689991)) (lf 7852040213) (lf 1080992019110461608) (lf 1523770)) (node (node (lf 720655664502898824) (lf 101166210138148) (lf 720655664502898824) (lf 720655664502898824)) (lf 127008023109831) (lf 16443662547) (lf 891817739512496148)) (node (node (lf 121506572230797) (lf 1062952877293404198) (lf 121506572230797) (lf 121506572230797)) (lf 14295916741) (lf 9445872513899808129212) (lf 129755191410796)) (node (node (lf 468400752277372964) (lf 115454224498736) (lf 468400752277372964) (lf 468400752277372964)) (lf 1135030266232520860) (lf 3195229) (lf 1044909887320358920))) (node (node (node (lf 79174032212100) (lf 81367081975828) (lf 79174032212100) (lf 79174032212100)) (lf 9076653868811560468630) (lf 16846250155) (lf 138554572243056)) (node (node (lf 12013756563) (lf 111055640854564) (lf 12013756563) (lf 12013756563)) (lf 1053962173398212746) (lf 138554908754132) (lf 107758515421220)) (node (node (lf 8117414155484147122316) (lf 909830490230964266) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 531476438915366934) (lf 1958079) (lf 1062958370959122502)) (node (node (lf 128655344099466) (lf 1098981675117740082) (lf 128655344099466) (lf 128655344099466)) (lf 1153045214564941984) (lf 85771570872336) (lf 8707908112678497615880))) (node (node (node (lf 1155085) (lf 990873288056373268) (lf 1155085) (lf 1155085)) (lf 138001260109979) (lf 7584210991) (lf 909801897895477256)) (node (node (lf 1237015) (lf 107764756545572) (lf 1237015) (lf 1237015)) (lf 1513271052884099088) (lf 16980599027) (lf 105014769352746)) (node (node (lf 8191210140627507527822) (lf 12617973808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1794139) (lf 3227913) (lf 630578717843881992)) (node (node (lf 26941189349415) (lf 1098993770148298834) (lf 26941189349415) (lf 26941189349415)) (lf 7315693605) (lf 131951059927056) (lf 103363488546828))))))
set_option maxRecDepth 524288 in
private def p20055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95e083825696e72bbc02f411d823a03bc0ac4b7181ae08ba192c32506b52dbe055821096db29a45638b1296d7003c0794b69872605cc2c54b1381562c4a5b3c5710b212d960c18b40856700c41594b6394d603e2262c29909892d860158aef00252d7e0b980c696bb00b41564b5b88c2162a5acc0d701f10eee2b383ba833b0674114801296af047408f84e296ab021c5514b53823a047c0094b51824a05fa5a7c12115952d3608e80ef02b52d2e06c834301f12d260e98942968f13b42b144c58a120a14240c4c50ac508062408200968b011402f4b4388be07825a0c56907bd2cfe22b81da903307bc40c4b3d80620ab2246c20b042212340ef4b3b8a1e0e52275c4eb020a0d8259cc8031032078c4154b37805e022a59ac09d018d2cce0c28b318142031a597c04303452cb60f5892a965710840d14b29881a0aaa1ddc18307760f7a593c12307252c9621582c8964705cc0604b21825a143c1c94b1f813e083a58ec09f16292c6e2038440963301cc0484b178a060e4a58ac489041d2c4e249820e962310241554b0f8aee1652586c1b511cd2bbe01f804102fd2b16202843c957f121c1774a93890e12a253fc3a507a929f619788768bb71e2419987a68bb3122410645d781c6132c11a45d5801a29fa2e4c29d1589171e1e68aee8b8b007455f45018a022a4a2c6c02914f916162c685848b0716342c145b38b8a16ca2e1c5d50b8517062eb85c08b5f175c2d745a98bae16a22d6c5db0b590f8e2ec83e28adb17642b645b78bb216da1f1c5c707c515d62e483e2800b15d400245738ae600122b6c56d00090d7e1e3835e86c30f1c1b04af9879a2be2575c29915d503de1e680f695a70a645694aa788562a9a555c4cb15552a661e68a9881fb0a7407e4b0b80620aba536c29914d9295e1da8a5694bf00cc52f420d853a0832109c29d04250bc61e882f0871b0f341c642eb87a20baa174c3d105d10bbe1e882ee84b30a6c12c425d8536097212fc29b04bd0a2614c828885070a64141428185320a021b7c3cf06dd095e14d825684b70a6c12d4395879a0e521c8c3cd07210e3e1e6838e87270f341c943df87960f7a53dc29b14f52c260188a5c960f101c26e4b05818e011c0d14b0381b203ea580c3ed09b92bfe023817e95fb0d3403242b3881a0aca57dc46b08da0fc257cc12b01ed2bde027842b05952bd605380a300252bce28183b50a792bc614e809f01f928861998a2095df04ac04d817e95db10142204aeb8a0a0a0a1ecc3c307b12ba601682b095cf10842204ae5890a120c1f84a2f884210f2512c8b7144a0cc45174ae38a9a154c29c4ae1935e221419889cc87ab0f0c1ea4adf88c20fc2142c29905090176021805c95bb03641914adb95ae2b6602181a495af10a4212856295ab03641904ad38a0a0a12549c565152516062e785c50b012b4620f82c6937b26dc4de82e3138d2b3e21081a0959b0254101428785320a1a565c2990a0a0a1a564c12102b92b1e230807d03bd084614e8210958b0834561c491091a0fc2560c5f90102183a55fc3f905491e063c087b7016620823c0c0b5016e1e0255ec3fd054d165e2e285969577102c29984dc957314d455bc34b09bd294e2158a5281db03b409a4ab5880a108455042ed879602841764ab388fe086404a82009563027c0624aaf87fa0a8a064c1850125030e064816d01852ab605080c09557038c192457d8afa1642554c01d05452a9e1238a52954b048c08f82d895470f3c23c8013023a05fa550c501153f13fc1f84093813e031a047c08f0012024a54ec07305b529a61e880ab14d12a6e03982dc9533141c18a839087af0f0c1eb4a97805e29ac0094a9585321434549c4830ac52a461e682990a1e158a547c033055d058626580e30465057e0af816902c12a3620c803d057915f62ed857c951712242574a898a0a158a543c15501212a162b28538950715bc2c74a8187ca0b1a1e0c153078129fe020803f000e29f413a817e8ba7175c2e94a7d829202f40444a7b89ea043c12d45a58b4a17642c744018802009419d82a694f3129c252856294ef040c08a4a7586a60192539c487095d03f6244821081ef140c1c8406581fa002c07b406380ca001c0314a718842070c126804b034912ce53580f2895b12b42a784b294df118403e82da94db14341414a6b81aa034c0bf4a6989260bb2107c29d041d150e1e8849305e115062a0854b0a85162e1e882ec8af315e42c54a678b1216862e285a08b3717642d2456f8ade166a532c00114c7105c0c745bd8b3a169a2bbc5770b79298600085cd882a0aea2b8c5710b9916762b8859c94bf0d441564a5d88120aba105c29d0415161e2ec858694b703641a180fa88f30424086801288eb11e41f3847494b3042c083801294af140c091839094ab12bc20284b094a7013c0d24a5181ae08ca271c05900b6004a26fc4e307d2137a4a8c81b102607d44a8481b83e207bc0f1881a949f1fec47481ed118d24a649488eb03e62032526c1f503e220ca525c0d7149313041194a4782d605c40ae4a45823e048c16e4a4382da05cc0ae4a41848e099251fc3ed0456069a41ac8350ffe08ec4254a3d8aa2152c090828493b323d44ec823b13e928ee51d849d0932267a51dc9a1093e287251cc6510c9e0be42fc4a37808e012c0bf4a3580620aca519c02f01f5) (ReplayFast.packedGroup 6 0x212c0ef826f0da11bc600586ed06661bc448e80b3018617e2378c00b0dda0ccc1f381f5001207a450f896f03be09bc11c89e68ddb0fa43788701117621a4376823b11191c060fa81f310bd1bc63f987e30fea0fa411d87eb0fd207ac37487e48ddb07a444f886f0dd309bc11a46e5851608d2370c513074d1a7620a869c8dbb091c0d246db882e2dda368c239106d1b3624c84348d930d741ba46b9848e08ca35bc4f517311ac600880908d5b2c3c15346a987062b7234bc29917b11a3e008808c8d170a6414646358c6a098c113868f0d2e08e4345468f97a21a3c3588bd104721c02347c6a90d1e1adc11f872e8d531a3c11d82390d991a3e14c868f03d60a3c29986c88d1f07ac11c8299176e1cb2322c0d109720c2a31ac263044e1ca411c86b88af3115423b45618af21662113c2270d1e2f5414c829b053a08bc5b8823100220fbc26081e10da21b6c14786e90dba1ab41988557053215842a8829d051a055452b86ed06b614e45f386e5070219140e98634844f1bc411386a90de2089c11f868a844f1b841134703801a023237ec00b0df30044045422785320a6c11886b307de089c0f186b08d531aa437ac29905362f2a378c29905362dc2113c299053a089a370c29905360a7411f822f046200441f784c103c21c1c0f187248d3b00ec34e46d9882a1afa36bc0570b0210d235fc49f08691a7617182ba8d33105421a467b80862dd22dec5bd05a1041637e867b02091a1e0a780908afb0074152857d00ad19ee14d829d159e070c38686d903c6067c38145758b4215d231bc3eb08ed18c600e85830b320a8a0cfc29905360a740ed8be903b10416082819f0c620fec1fc86dc8c631d2c20186f0833f04140cf86fc8b9b0fac237422588aa2a720cfc225033d118e2988ab6857b0fbc26e4225844a098e5e186d8844b0a6411286f9057a0a3c13142bd8a66098e5e18732844b089411d870b03c62f3c38042378536098a0cfc19f05320a7411286d70e5a08dc1f581eb17e108de14c829b053a069c00681eb17e5089614c829b053a08c411783ed001e069a0cfc19f0449089e03881e0844b1bc43ba81f10e39067e0cf8225044e1a1c5da81c10e69089e11b8779044e07ac33d422785360a7402181a707d6089a11bc5570532157c14d829d044e0fac23181a7001a0762113c299053a07c40f581db0dfd08962af8551053a1bd425586d30936068610a8630833f2fb414c829b053a08dc0d481bb033e068436e86e10dea00dc00683eb082600740f086d1044a1b9416d82e10b9a15bc2c78aa8844b112c14c829b00d60a8c2c783e30ada089c1128636846f2fb414c82370dc21d7411c81f50d7e1cf45e6869c846f1a6436e86f5046e0af437246bb8932194211bc01d082a00ec22482a30b1e15bc11b83e2857b007420a803b0ef21b4422586bb0aea12e4151858f0ade2e9415e46bb8b2e2aa234ccbef0e9e0a6411c86bb0e720a340fa814f0d312fbe554801b082a00ec14d85990b22160c2b88057086a088c132870c8ef30a6414e873788c201f40f046f98536099439b4237857a12e45d241058dfa0414207840d053a0a6c1f281a705320f9c00683e9001e08dc00382ad05320a740f086f90da21c1c11d87008df31de437c86d706a208f4356477997de07ac3bc4bef84760d4411f86b68237113c168410597ee1bf45f682990abe05f414d829d055e0aac003800917de069c1f582dd05e218fc31686390c9a191c082811b17e92fde15586fd17da05ec2ad833f06de192a5fac3c90132059a5f9c1d90e012fc60ed870097df155c0ba833f06920e425f6c29b053a2fae215804f034d2fa61f5800d034d2f9e22a8a9a97cb00340454be386c60b2215bc415056d2f861c18a9a97bf0d8c5eec04505912f6e20782aa97b314dc0aa829286ab103c1aa4bd7897e136a1aac35514692f5614c829b01c6132c11b4bd388122ee25e8c299053a2f025e7c299053a2cfa5e6c14f05192f2e260823086af0d5c0a880649793004407c46fd97861bf25e3c4bf178b101c2704bbb80562eea5e1c29b04c928ce0a88a32978301c40ec4bbf882a00ec15e4ad586c62b525dec363083e0b225ddc0d901f12ee601682ae976f14cc1474bb585360a74021819e97670fb4163831d06dd1206264848093fb224c4fe823f11ed2ec62078b0a975f15a45d6c18507bd2eae26b84d915850d86273810306c12ea6096850f07212e9e04d809d00252e9608184e706bd2e8e48687d3036e26823efc9d30fbe06dc4924ba188060a923e5c7cb174223e40db898c974306f40dd88d68f971edc3e581b90f392a5e0388a96905f01c40484245820213a41224809901207d40f988e6901320bc0f88808973f2e7c41081f10ff92e7e0fa81f311ad2e7641e81ef11f52e6e49289d303de216a5ccc10f06dd2e5e27384f681bb038406e817e972b07cc4914b9382ba2b2408f81de972300240068060971f001c0068090971b10e42564b8b853204840bf4b89875e0f7a5c3c121050d2e162a585090a1a29541f84b5b83ba122c5ad4b83892602ac1774b8183d21b4a5bfc8d9104607a44a144fd828a29aa136c1d309fa046c1364b7d80e22dee22b81dc969f0a2c5a7444582422b4a1cec4c109c103b608c839d01d9110e22183e508892de620584dc96ef00e40c84b6f89262dba5bac02b00bd)) (q (ReplayFast.packedGroup 6 0x153c145853e8e6b106439a48bb82aa2fb2446c19304c909c606f82708f8b00fc0c482210c491cce399879304721f12437c86f047e08e44b78c3d13cd21be45d886f04762fbc137888c8f2f0b1c053820a83e71e8c027849311e100fe01f81f30f2d1df61ae837a8cc70df41bd833d06dd00fe3be81f30cc6231405d80bd119a101c01f48cd984a07cc1f388cf164a2332467c1cb040e2332462c663118a1df2466c8fb10c3079c464480b824a138a404c155052d1fe60148c570052306c105403f87ce157c2ae88fb11fa079c4648bef007e09bc54b88ed047a21823cbcb9f11f517b62f685e70bd70bcc2f5477d83e630940e481cf08120f9c626877d034206a41f983e50926065410382c70f2e233461488ce8be708842f947f78ff2202a0f9cc51187631446068b7300b2244440483f3035207043fb8919082e068421a82150926172c478858703e600f4531491386920ab2488c66318a22dcc05d80bd181a016c0e081a10abe15746198c2102fe01c423c854f06f62a1c1ef48cd919a2442467c8cf03ce244a044c06f01113116039808c918b305c014808911892dce48c8c44918b305c2af855d005216345b9480180820dba0f9c80103e6244a3fbc8c503e61fda621c221188531660148c36981b24646064c578146023262ac91b03e6200a628cc51034123360f388cc834308840d04c518cc6312462a8c5088cf119c3294c558886070c1f385591856030a629c65f0cba29fc30848d38442234a628c9190ca1313e096828891a7086c10a861c8f47013c0d147958f2a06cc3d1477d816e1df410387969017234c0f2880a82c7028c0b1477d8efa02dc59287978f4a079c3cb47f983e6079c3fc47a78e661e9a626c91b189607cc1038b251005312e48d81e711a131261108c448c7b040c080863c986705cc619820a988f01341b582c884e309c411a4c45843e17fa2f9c21f042a17ca621c21f043617b2121c243022608f427b4c4186460dba61fc289051930f61378bee811304f404446f9805e1be261dc1c7088530660038c368b4316242d08a8c9233246460c4c3986922cf261bc06f027a024260ccc19124930d61b882c29233127424d8918982f002460b4c2d830a0f9c1f280c9185930ce13a8079091930c613a81de82c701c410541338226058c0994c2f877a023a616c0c701421252615c09f1842031c5f7826f02d608022c0c58100ad30a601d86308df3053c37c80f2984f055404746638cc6243447a83e707e6242c20488ff03ce2ed4465807103ba081c4608c250352071c3cf8039043e18c600e8630984b08846064c23808a2b42318c63100ad308604f820a97ff134c4fa4ba5840e1252331c42f07ce157c5d2890d0936079c5da88cb00e20774249820714de07344818bff120a198c4804c1f813e30760c080c6983701c40464c19893e246a002c0690009305e006805e982b036c1194c13850e2e1c0948090974b243424d8c0c831f007401c818f174a015a608c0290119303e0c08156981b086c3124c0b808a0b1a532c417086a172c2e785870b2e29941514c098e7a0a8a5dac7ff03e624325cdc09f030202fa5c4c20703b52e162aa8b848d9b0fd4366480990122e6a56dcbb515b51d2e14c874a956f100c55b45c189ea170236dc1b50db52b561a18ad4957f060c5c44a5781422afa1e6c3cd14ad301e0b48173018925860f189608efb02d405b877c980b0a3c601c29702420a22600c3f915512ffe1f28029008a024404682cb017a175605d8aa2807f01c401f80430baa2ff624681d881f729ac07d4bfb805603e25fcc41b083a158a5d9c3b31765090e274824297ef0ebc5b24bf580e201b41074bb3861e2b360918390899b15642aa84cd15c9279602682c493c705c40b58158923b003c0848bb291e3108c16348b9809205fa10bc217159922be0c0809d02fd2196478891d047a2192444c889047208fc4f14889915e08ec444488b9172279411f888a917308ec11c88b897e7120411a43d187a202840bf4b9988562a822e0c341173116ee2e085ba915722ac48b823f14552fc624583f097df01c40ef4bed8a9e155429c4be9830a0312331c2e30cc52cde0a78071166d2f6626084dc97ab14dc14b4bcd851614f25dbc1c115b12e962c3857a96ef0fbc1f4847696cf053c0794b2580e207722d1c5830b45199e19486669647091c11846bf87f606e435f4ab7804e0a8a544c15300c9287e06b80f2913f0b8c40e418f882e00e40da818e90d3115c0ef4005870203440024645808601821c0c3810c8920de06b8234903b00f420c82ba800b15dc002480d82aa14ea3f9c3cf07a21d7231bc3e50c6d1fa62068b0a8fcb10343f0c34905551e6e26082348f1b09bc146420184be099204cc09904011e1e16282c3000e0f94157477987960f3c1bd477588aa0b5a3aec04505891d3e0278b248e971594544473d96ce10d239cc16916451cd601e818e85232ea41c8812305211cce399823b047a1e22399c78d047e1e6a396c4570e591cbe1378247045d1cb613781de8e5314dc38e42a985520aaa333c3810ccd1c7622b84768e0f115c239470189e20fc2378c45505b51bb60ee86d187d6068a2edc46105b90aa6018802d0066002c207840d0552192437683330da21f842ed81f50f0d1b46004800b0dda0ccc378885d066620341f381eb103a) (q (ReplayFast.packedGroup 6 0x12ba586c43708722a8257cc13110e920563fb88149123116c4484ae182a22c3253ec567192520f6281883c949f129463649ff88b62e2248ec4ed12390c5628383148f5f140c3d748cf89ea233a3d1c42b0f45111614584449003011440048b1805222c20f9c42503e525462528c9c91630eec04848318016003c03047dd8fba22c240aca4f102a25440f4883093f300b448947dd8fba1ffc0f588168fbb07d43ee49f7808a23c244bc40508e522562068bb8909b108c1728c0a8f27010c3c9483b866621323d4c7a910762b823cac795110a0cd443b479586720cdc4d741af8f2a06ba448c4251749205652781eb12a11f760f688ca8faf1f040dd88e881cb0d8c07240c1813e03023d6ca7d0ca1046e035811a8de32be4378418f83fe063a3cac8150f5a1e523eac891112e0cbc44a4793884a068a0c7c1b5031d1e463c8833b066227fa3c8c9f9066627da3c7c7d50f1e1e4419787928fab1f5419d83310fb91f563eb83330fa92c360178345160506be58687bf035e1e62586cca5161a22f2652c1bb035a24da3d4cae106660cec4d346b180161ac20d7c1bb035e1ea2651c5a505a132863e0879903d61ec264fc9c503d6252a64ec41b1589326e35b837a993330b45af80c707a2168264bc6490c9a03b43074c9589162a6c63a4c93876e0f7a643c20718c931562658c8690ab31540f8885503de3152648c8e103ea20aa647c8e7129e07ac4e94c8d928a07ac46d494791ba07ac4a34c3b928626840f588d890cb0df4432837a916321244b281e912192296458832f11492bae1b7837a94fb0bcc323483b94fa21f2320caeb18762b4a317c64103a618ba189c37d06260dea3e4c83b01621f220c8c03d0321322e1a6837c98e70edc29e4aff839e09340e6431d89a62e5a18cc319063a0dda531ca63002515762af855d18e62bfc0d347fd839e072c01487fc9913035c6144c8781c60c8a642c3ad0a71320e014805e99030ee45b24c7f82d20f7a099c0e902652f960038be498fb05741a6815694c7157c2ae80db14c5202e094880a98f7061463cc0a1018908060e0820098ef0dec087826493bb24144ee823b1431126e50b849b142931d605082ea98e7012c6304c71880e2efa637c4230585014604e810b00a106660068007033229640284c2d82d630b242dc10310b531b62028bbe98d70ff43184c618abe15542ae854f18c131a622c82da98cf01bc036817e8b430124163435f80de1682182c30506bd319622d81dc98c701e40bf4c6195ae069a62fc13701212d7e0b48b5e98a7116454e496192c2241210ac21518a531761db8bae985705ac61544fb89a613ea629cc530c5904d61cf81190269316e22d81da98af00fc5824c53844212243284c5183ce232a5cec1ef107113a65cf8b9c862b0ecc18a4243820213a4121443f883610fa24ac3ed07de1252626c10f06f1312e1d88a9884b3096c12c810b034530ee09481dc985b05e40634c2b82f20312614c02f01e5308622d8b2497e30b1c35b4bbf883610ea582c45108e5279e2478bf0862b0c54566496d89960fc22d0c13f012115162d0854492d700a40304927807e11ca2f8c2150be1222e4458c4a91e7048c19148c9815a05fa2f8c21f0be1230e03a81dc8caf135432b488b83e225ac0f1891a90df001c0068181012100fe01f821510dd22260c581ca90df122431648678436186e10a861a90a30dec428837c8f5b06e40d587ac90cb0cfc1b74851861e1ada40dcb2f160920560de81b1036e230a3fbc81b0fed1ff6021805e8f5f0ed459347a784de076a2f0c21b043e08542f0448d821e097a0b1c1630919186607480eb0c311cce02981cc8b4306f40db85a08c7b222c2d0c8510b42249a308c88910c9168e01d8bbf0b46015a2a2c7330f4d145628a854509ed171e2e387fd03c620522e3c1ef03ca23222d0c23d047e23ca07fc5a10e6900fe612821f044217fc110861100a600fc20585550a9e068404f8867030a11d407f85c710de14f22e3c1150f5e064c31e40ff86e206141f284931816027c02980ff07d2157c2ae855906de037427185c70645219e0d082210c2200fc1f284931816014c2ac837b10ce18ec080811492d306041e847af8abe157461987ae91fb09940e5486f876e0de2433c4050326072c4f38c208c233094624803f034210140e681930442307c31d86110202216e074811290a3222c433483d875a0e4a408c1cd0f8b064c13281ce832b009c153403f9892068404f849303fa20f4110803f03de078c0f887c503520fcc1f28195038e07046058c2110de204442d885111fa1a62437c05307ce157c2ae80bd00e22fbc27181250f5f05fc07fc0ff0229065624980af03520fcc43781cd0316065410387af11e225b400d8969152f00ec2c0869890df030c0e183e7080e15542a78559185a307c6298c2b0a7520f6624803f03de078c0f887c5034220f461481ca907b20f461d81c51842101c02c809f07ce157c2aa855d017a058c5f78a9709c604940bf80db10de0a1261dc1c91853081c4ac4c0d821e0dea5b9ca6b02212a1e27484f8822f03a408b4a6381be05fa4b7c0a112dd279e0e086b7021e097c07185d703aa138a4b7c06f00e60f4462382ea922322340e648fd8b96161c39a48ed816e17fa467c10f04b923361a68a888f6b003c02f47af8f6a081c3d748c58aaa) (ReplayFast.packedGroup 6 0xf241e187510d0a1a542d5870905f51a561f3859b0b6e11243a2869197c21cc43a3468580021a6c00087510cff07d436f45b98c9e194442683db09510c1e00083070e9a10143a886df03e21c3a183c001060e088a1f9c14f19110c1e3a483c9078a0f1c1e183f30e8e12dc19583070b7216b417d849f0e1d0fce1f4874905721d4436f83f30cfe1a14344c69b03de1c3a342cbe707520c3c324467f8dbe1d14332c70f07920f141e1849f05f616ac2d9859b0b9e0b341f086be87e70fa43a486df06721af456a8743082a0adc2b785cb0d7e1c3a15cc3c9078612641d382fb0e8e16ac2d8856f0b860adc370874306722b5435e40018446000415c83f28b53163c2c8856f0b5a0adc2bb876f0b521d7a2bbc3c90786126417d43f387e619542c7856f056e15da32acab705420cd437745778aee1b8c62d849f0e2115de1f985a90caa247c2bb86ea8cab009c62d82a5093e1c622d4c36307530f1c32542b98002088c1f483f305720ea401082a50546163c2b7859b056e059437586e30dce0e0c1b1833d063d0ea611183f3075216561978577977615dc2ca82a08753088c00082b90d220fa41f383f307920f143758be10dce0cf41d486e3056e167c2b785a90b1e0b3c00182a287530f1c56a83630d5e0cec3324345856e1004150832f0d490ae6000842f0446104415c8cc118b602bc24b849f08ea0d140478694868b0f141e183b5077619ba15cc3f3004e0a941f482a31982163c05a859b02ca1c4c11f87190d521ad20b2c3c9078a1d4a000c22307d2000415c84050d0a163c32a859b02ca1a2433c8449004e1b3c33f868107060d1411f867682cb16442d6858f0b360f9c1f983c90786007415283a908920bf405981650d221bac5f086e682cb08fc0b281128d4b1a8c3468ad50d3d1a161f98aa90d1219e40138aae8cab16542e186550d121a0c19a86e08cab163c2b783e907e60f241e3801d054a195419a833b0ed61b1456a8cd10eb119562ca85c307e60ea43708a33016e1c6a1d4c6f3198202dc39142b987e61a1415c8771066a28cc05b871e85730fcc00e82a50eda0fa41d483450d8e0cec19e82b887530f241e283c307061d94554858f0b22166c2d68449059e0bf417d877700d202bc24b86a5011e0ed423a40018002088a15cc3c50ca900061d483e907e60f241e38001006e011436082a10b1e16542b7859b0b6e170c15c844917761b843ab87550eb21aa436a4345868a2b72360c001008a00dc1d483c9078e0cd419d832f0e0a163c2b782b90dc61b043ab4705956e2abc37786af0dd600845708690800300045ba86d48d530d1435446d587520f241e187050d5e10042c885ad05f6127436a46e1878a0f0c37047058752316c24e823f0d690ea61f986f3004e0a9455b858f0b3615bc1d484050ede1d6c382823f0d951c161e483c5005603640098067059e1d9c039807d0d4e07a4382475b87920f1c01b804505721d7a1d4c6f3156e163c2b783c9078e08fc36383a9006e011415c875a87530fcc01382a50eda00ac55b85950b86163c2cd83c507861dec3b88335075204bc52d477b87d20f241e2802b068a036456e80130706019c1678764854b0cbc15246f3957a1bca000c0af07d20f241e383c3161e0cec197877b19820bf42d585ad0ade1644557800105721b8c3578ad50dd51dee05783f307920f0c3bd8cb105452c3e05783f314650a961528b0f17770f141e384b7060d1dee013877b157b101437b4a3387920f0c17e859305411dee01386f28e8302f41e84731896e0f141e3830d060e032c06783270b7728cc35e43a7878a0f1c25b832b074e16ec18343a7878a0f0c289832b074d1c9e03980128e13127438746cf878a0f1c19784b70d9e2af2360c23f0d820d0c5dd46fb866a0cec3ac8ae10d811b3e58783068d5701b4039858a88930f241e284490599088e11186cf0e4e1bec0f781e30d561c240f8823900e21dec3a0872d0e6116d602b85830b690ade1e483c7056d1d4e03482ce8447088c3a98c9d04460d443a94a938ca2191c32785691525334601d82b899830f241e18ab71963164c17e42238e4e1bec1e483c3156e316c2c885ad04460bf262dc3c90786330253bc5f90c9e0bd4323473798b61cdc2c5405580aa29da064c569163a32c45458a5501922fd4458871c8bb701f42ed4ccd809e3332667c569090e0f7c0b682ee8d1f002c3474a37946e069a666c42b058d332e24480fd1987330c1064cc987d60f9c2204657890208c2263c4d30cad028e00680a3034a03f2261c4c70986158a663c4ed0ac6131c1b7491f866a0cbc48f4cc5881a0aba661c0a303bd330655b859305f532fe568841f0b42013c07e4cbd8842069265dc5f900aa187a2c9c5af0b2512f625e84bb0ac532e60e18ae6996f14141444cb5880a10ea1e6c18101420f340624c1d8302303c29b8158879b30740508a57090e162c2b284af09622f9c20f8bdf079930760508c1c9967056403f86349963027c5f44caf88aa0b7a656c4270ac532ae5fc843a98df1d3c108849318dd32a60098af50086084249ec1ab1279329e210843a8c1b087c110860c93530fb42d047958f2a26a44e8833b10fd269e19b89a68b9b0f942e64049859201242c54ca593522724198887e993b00cc1564c93877a1502636c5550a962c342554ba5947626625c4c5550a96)))) (q (q (ReplayFast.packedGroup 6 0x9f456f84110ac51a0e11a8c4b0d051c3e022896b180d1c265b788f104211c16295851f0ac5104626c835b0a5610422c9c59305fd1bee5b788f10422027c03141b3921606cc460461b8c36018a350c5650c6d186e350861a8def109c27a8bdc8de7148431b46a18de61e8c13586a08de7011420f8c2315da25ac0508b9116b61fda1c4c38906b51bbe24389f68a2f0e9428b46eb88a2114c2b146e798ce2322371c2150d211b8624486a28dbf08145a888688dab2b0c1f88457041d1b465a9818102fe03140428a588d9f114422b8b1e857b0f9c15e462b8c520bd431546cb897e0c8a363cb6f14dd126e51d849a8d8b07740ec86c388be0a12360c02105451a5622b86948d7b009415146b58142026c16d46af87f22992354c0210d4f0fe420b8c088d431a8445f81b311f11a96256821508ee1a8e2b284b08d4306e449e469f8a9a1a6e2ac84b08d2b21a40ed807504211a4604f821085530aa4156468d8142088a344c45717dd123627a848c8d0f25f411c88848d070b7436885db16260b62340c3ed07d210ea33fc1a5159e011c107467d88121f8233cc23b047e221a33bc8a10472277a33ac193042119b624382c105dd19960ec80a50e6d12f63bc84bc879f0f3c5a3465d87da0fa42204655864e01943ca45d1821e13d453d825f0b87064c13545bf830a01cc176855f091e25ba2ddc1c5149e08422dcc18102b516ce11e88ea84b307640ed801104b116c60ec807518c516ae0d687b68b531e443ea425987d60fbc11a82588b4f18dc22045a584d609722cfc4f506f1167622a82dc8b2b2dcc0bf443d87d60f9c21e44a985c612a22bbc3eb07ce10ea2a3c29d0ad212242b1450b96a6055a283c011001203ca265c55f02fa162a25bcaf9104512a66518ab6893b00bc3434491998a12aa224c7a3015633321fbc12303060ebc0ad43cd805e2d621e4c29d0922158a1e3cae509610f0e20f82c282570eec26f41278256049a1d4c0290e4d0e9e203843a872b0ba4180858a85730ae417743838816101c2544345880e136a186c13b01e900062a38001099e13da093c12700250c060b982e707290bee0c08aac859b2ee406142b982f20dba15bc12d16750ac62b383ad18fe20f2152c5070a160fc2111c4870b150006000822285430c9c1bc42238a8e13e20b2c0a105dd032e03d82dc8067107427683f08007159425740018066000415b822300060a841e283c702ca1a6c15287450aee16ac2db82b10e8e12dc5dd830d064e0ccc06585ba85630d8c16642a5893211220b2c0330446000c150867e80670594000c2b90006088c0198001067e1dac2d986ee80030ae4019800304460fdc0008ae9054a1a0a019c0030932088c1fb800107920f0c180849d05f616c42e186e1064e0ce415880330d5d0c06000822306020c9c19c8ae9056200cc33b43018446000c24c83a7056e0ad400083c907861b842df85ad060202bc16785d10cf228d411f81f50ce90b3e0168b448573088c00182a10e92088c00182a1074e1d1c15c84cb0e5608ec36f42b78446000c150849907920f0c15b83450e850ade001849904460fdc00083c907860b3c57482fb0b5615bc15b867d093a1b8a167c0030932088c1e483c3064e0cfc1678664868b0adc2cf85af05f50a9624e86ee8543126423283f7085e15dc22485ab0b5a15bc2c882b708020a845578aa9066a0cbc01086750d220a84197833515520f0c15283450ed616e4340434586c61954166c3c5078e0e0c33642a5865e1bec3ab400380060b3415242fd8152004a167c56f0b6e0adc5dd8756859b0b341938b28859b0f0c32483a906e2193a152c0030002088c54786cb047e1bda0b2c0010fc1000e11183f7078a0f1c32e8003059e00840b282a505461d9c3b7858f059a15bc3b982b707061d7c1b1866c859f1974001822307ee1654353876f059a1dcc19e864906762b8436542cd87ee0cd42d482a082cb00840b285a50545000e000822307920f0c344800305fa0bec057849708e6111c1f78455059e023c56082cc859f0f141e183bb0f5e19ba166c3f707920f1435082cd0b4e166c2ce858f0689000e1fb83c9078a16ac2d6856f0b36164415b82a31552100415080150006008419a832f059e1a342398691079a19d633a86a2879b2c640398a9d079a023233ac6a50d3e19d41f68bde8d231a843b1876115c21b0a346c3ef08aa1d843aa8ad50d851a2611183f700020f241e283c308ee11d422383ef08aa125c17d85ab0b5a15bc2cd8591056e0b3420082a10eaa1b0c1978ad50ec11a1627687008cbb088c36f823b047e1cac39d86bd01ae1a240178b668cb30fac23945d1867e1a022d9c3a7047e0d44362449d837612641e483c305f616b42d985d10b9e10d426983e108d111261e483c308920bec183c5ad0b4d00060008223060e1024206849d0cba12b424c86588cbb127420684090e4612b424f8659878e0f0c32c865d06e22cf224ec40d0812127437b849907920f0c549449d893a1a141568033047e1a32342c40d0d4e0f141e383270d0a16dc5dd86a30c960c3c326468589320f241e186658b560bea24ec40d03de07d43914307800210242068777095a1c7c24e865080030c1c00082230d0a1cec29b86df07920f0c332874508ea125c17d85ab0b6e1a241f386908ccb1b7c20286650e991a1618380010446) (ReplayFast.packedGroup 6 0x7c450b87d30072006c0f1896503de212459283eb00fa284439f80af00ae15ec2b7889f141a32644378ad08f6717c405786bf03c61a1c4aa8b7d0fd2256c43381c703861ecc540892c92ab10143938b7b08ae28fc004800d00c21bbc239406180c2030a377c4a516f6115c34a8079147510d61fd8a9308691afe37786bf16fa1d5625681a08d7f17c437781f103c61a1c4b2896112c61fa44ad886703421afc0e68755199a2fac346824708aa1a944aa840b0476259a35fc1c1125a105c35f8a938b9e165c55b46ef83de211c393886700fa210c42286870be2030c0e0880f082e068434686bf1526172c2b2856f0962227c37788409527105c39381f103de212403e88430d7e172c2b7889f108218dc605475583c625844b187b30eaa2572540c1b70b07006c01c80570b06166455b4a79848e2faa36bc039082e1b5a535c577164929966648b2494c3129451d4a5b880a1c1a51fc42116f6115c202800d00f2076c1f88a3f0a120a1238cc02900861c6252bc84310820b8c4224719964a01c41f5871903b11bee4808a570df6089448146fb87f21b6417186fb0b95293e32c843a949b1d740d34a4590e20232151c3f905c629841514a3b886e101425384c507e11c6600981a7024a08a438c4a3781ae004a343c8f503c607c40f7895713e62df441c45b38d0e16ca519c8eb149a275a42ac85519222712403c807172a23924fbc5211061277e0b7817d0189276e2a68559095d25f606d81108d0f08fc3434947928e26d24a6c8e5129a07ac4e7496f96f6171a49ec4e9111524a61b7854d0aa615642ad84af110d222e5cf898e8e8b222c3a241e5967201fc0f288e103d2252a48fc23f113523e62408232916f175c5908aaa9127224c11c89da916704a40928012907b20f45c742cd859a12b45848bd301850b363f4840d05991d6e60182828947128c3ad8862832b100c0ca48a795ea084a025c04b008e05fa452c173154a291424582ee9147229445388b3066a228a453c3290656229a452c8a5116d23c6210871b094e2e141f884ef0ac523462908476919301e40bf446788ce19423bcc2db05b211741c8404d8ef20132184c7790611108e3bc84228ec31de43b047538ef21d4a32bc7790cad1b7e3bc86de8dcf1de437346eb8ef21baa382c7790e091b463bc86d08b2b1de42ca48b98ef22d8a2d8c7790b610f263bc83c8915f1de466348a18ef22fca443c779195521c63bc8c6689871de4261485d8ef228da07dc77901f520f63bc88ae90631de45fc474b8ef21d2a240c779090113f63bc84fc90331de45c540dd8ef20372262c7790989205e3bc8aee8a031de428048038ef22b6a3fbc77914f11fce3bc8a9489671de425947e18ef229aa2b1c7790ac505fe3bc817e8b6b0b8c01d85b505fd1f563bc804d058d1e5617186468dd31304374479180860714595462785f2189a133c24104cd185e20586168e67001c5b54671869a2fea337c02b01e5185e22b853308e1184e39981588c0f182c1cc8606873f184c339866f073e1852309c6710c2e0e64309467187360e9433847338fd20d6a381c3ef07d211ca27fc0070e0512fe19184bf09fe14f21c4c2ad0556001c5404385870a0e22080c245150e04040c5842f0e6604523bdc3ad17591dde40d886f03451dce0e58062861300a46418013017a319a067c0cf06620c223b8c33f16211dbe2038bd88227040c089476d891a09923b5c977138e08ec47047679322235c3b2c23b12e11d8e44288710476217a0bac17502de32ca026c04d11711d865b0815880fb01f423081dc8ebf2f9c16e845d0a7d1d763bc8ad68eb7243c11e88ee8eb3219c10f809f0bc91d5e5348ccc8bd70bdc2f5475583720fec00d8581807602dc2c086d8868f0d1c5e345758aea0aea037c06f18bd0ade54e82b68ea70fc4280843a8847108c65641e583ca078c40c41e591a207944014751925207bc0f8885c8b6716cc46a474d84d2171a3a3c555096105de0ba81768c370ca430d45ab835616aa38fc3110e8d1c5e092871e8cdb02a43364675891219d22a3c34f17b50f2e1e585468003000438b4749992a05923a3c3ed17e11576212855c8e8b327c47047438142162a39dccb705191cde24683788173025c05c473198a22432395c7ff03ca232a393c1e303de205a391c5030a791c7e11482888e3710840e28ad88e330a14140845f16491c4e20183f911cd12de25b899c8e23043c27a866288df101423746c9864e1b22387c5ab125d1bee2cd811a82cf155429e41198232059a37bc5530a791ab61de835a8b8f171c33c46839282235c0f5898e8cf3250446b81e9104119de2b484ae85e30284178417782ee158a30dc02708061ab41c0419188320642064c4890191150e26989bc894719e433b444988fa128a208c48705d109f6055854283e7186c0f986ef00c610442248af114a633345b6827d04d629ec13788f484fb086c30d81f304fa2bc42b5c21f0bc909f630d8a53082209f40f986ef0c36294c666856b0892104453d8b6d04de2e72224c5d90892083a2b5c04512d510463a78b6f0eb907ce221861b008a1bec031874f14a6186c0f9827d954e17420f9c1f3089233343a78a530c360a74387858b14f601143f98b130dee25ac63d8061005a00ac4188b9108560d8c2088b6d053a09f42b58562882329ec1be86830456)) (q (ReplayFast.packedGroup 6 0x12242e78af0836701745da8625035701743ff81b300c21224258854b002e2bc402e89051216301c06180af176a1cac0f9849f07f21b042c885710b5a0bfc1708ccd120206ac0d486d8836701744858905002e030c0578bb5036607ca0f7c045199a1c220d9c49f00ba0fe401086c1184a16440d485710b5a1cf436c82ff082624041708c0a83570fe4360859111ea16b413482ff048e1ecc1428ac681a3164c600401781a2018400b805d176a1cac22b8c4901fa332c0b98a610bcd034602e80171182242c20b81b300c21ffc5da81ef189223fc07e8cc5005a07342f3401780ba07f43cf8bb50e56115c0d5840508420fc4030829d002e33343a78b6d006614243fb8c48802f017448287ff002e02c4395806112022e0c01d80d100ae15ec2b7859b043a0f8453789030f6601a4168421d920204b415d40d180ba240401d87ff002e02c45da872b08ae101421083f100c2081c14e81a9043a0a8c24084c311de241c53780d112061ecc03482ff0b5e15ca151c405094e28ba0fec1ab00ba2ed43958061040e0a742e78c48835701743ff81ab0f3e02c42fc41ab80ba2ed40d581f3912a23fa0d5c05d12161cac3ff81ab120907be010873d092e31220d5c3f9093e02d436085910ae216b417f82e103561a64666890083570b840d481f3025b29bc3d9405d80c2017404f85b50b8503fe2aa8029017a01644058a630509017615181f1025a07bc424806103fa01745b7893f03562c245028027189232fc506873501fe16241ae859705422e8202ec05d17461f4c50b80b70bca070c4f9405d8052071402e42a380c216d437182a28b87085410845b583e204b403089f30b860992151c12d095a04b40f88a1d142e127c0f1896503de212460d802911da1f4a0f3c11102fd04b603081e708ae232c24482a30d1204b420284a70b6a03f40c7c173031d179e10d87588b6b129c20286890912115c14e842111e20fc42628b5f0242023a096c1e705461a2403088cb0912115c37084b10a9a152c0968af101fa05cc0bc828508ee306c1f48029039a1a3c2d28232825b232c03084890962152c37081e7054601c4344849708ae0a74102886f08ee0fa420685e70bf6188c3e88a03142a02dc2da822517ce0b8409686af050916d63e8801b142a283c3ab85b51415188e370845708ee103414e8689091212c410285fb00e2102c3118a010f9a281c05b85f9018e0604048802f047e2262311c6e108ae11dc14e8689091212c4102886f0bf601c42f3840b07d215a42a584970e4e2e0c3438b5f018e188c1424687983629dc01787cf14121a1c44d47278dc2115c23b829d0d121224258820510de17ec03885e708160fa42a5875717ce04b41428c6f0e4e031c311c1810d621ae40e78bff0c451c9e2b4854b011e2ecc1be46dd93ea08fc44746af956e16442d686af015e0bfc52089ea8d5f1a3c35c81cf0ad517ee03880290086306c04880bd16aa1b4451e897d1031179e0d481b90e4e27c401480430dba28f404842a380c2232c24481e708ae07bc1518af1199603f45b7880f03aa05cc0d585fb080a129c51d84c507e2107420f8a91195e295c10f85e68bf707bc42382a3101e06ac465806103ce115c24b81fd0dc211dc20686af107d0a8e03088cb0912079c22b81ef053a0a8c20284a708420fc425e84811069173e2028457038a23c45c881de854717ec0f780c3125a17ec06181ef108a018446586e1108e0fec0dc81e708ae07cc5c188410db2172c2e7856f0b2e11dc537840d10860a8c41f45fb80c2232c37085fa8ceb0f3c57d45fb83de211c0f38061040a232c22b89270cea17ec23b492d838220e2493c1b90ad5232e0f3845700c2312404f87eb1196247e2028ca69197232c0f3868900c2312404f8c2508ea247c5af80c7039e2b4c0c087030d621ae248fc0710d120a7405e880b09c61b7c06d8ad2921f010c4b548cb80c2312404f81e708ae1fac0f7806103ce115c61281930bf611ca3f5c92704211d5648f8a188e4f06e40db87d08df71c0c11945fb87d2102c42585fb10691afe29284bc8bf708fc52887ea83cf078c0308b130e4e08944af81e7163a1764666895d12c20b8c10f85fa83cf01840f38c488d0f0fec34c85cf0b2e03ac2e241ff806202320f3c6cf124e2c7a0c7c4c507e210743a5847680c31afc0308bb5031e1a1c48681e711962c941f583e7088232e40d481c711821e7c01c85f1015e31ac0c6cb0911fd018635f80610fd22df447f818f085e1a1c46585f1015e1bec3cf801d10ce06a40e188c1007207fc02b857b0b0e2a1c0c646fb831e1a1c0e3886680c306840c786bf0e562dec51f86ef0012003403085e08c4b1014383872a831f063c3aa42cd839a18920c7c1a10d7e24b43cf82cd16fa1fa447f890b0be202bc465818f118206f4131868712c21bec2158ccd17d632643468247030211544778b190d4a00bc2058863047a243a496c2cd16fa258435f87e911fe1a1c48588cb093e219c0d481c1118207fc357486f87ca0fac35247b392060b8c48042cd8be21afc48582cd01851cfe1b582c48e7b0fe460442cd8d7e1cac3ff8b7b0d0e2e440d481c11182105c0d086bf120a127c39e82cd11fd1cf61fc873d0d811afe34381e303e207bc35f85f10f6625944248b2507d60f9c65c8441087624fc0d481c703e2078c4b2807d0d1a) (q (ReplayFast.packedGroup 6 0x18400b81a309d205545d78b09029e05d409e8085010e060421c843716621f541bd8061185a20f44948313002513a60d18061042a005c2fa830906f60de462e82968613129c5c786b10872075c2748baf0d2e06341b6830889d32e3c358868b094e0c241c584e883af2e3c3588439043a2d7c0eb869116fa15ca2f3c2990ac61fcc2f345f5842a005c001829683af129c21c843703ae0a5455a867483af17d43fb803309ea069c0eb8b1c89d31fdc37588d08347030c03081a3038e13a20d1c061042a071434881c703462fa404d896e834701844ef8215038a1a440e384390b8e018400b827708ae1fdc019837a80c3068c03088668db300a460b808c8bf71ccc5ba44ed8aca13b42b141a380c217c410a81a300b217ec00b86d9017a02ec25885510ad21b7e2b2837b0d820a5a36cc2150bf61a8c36c84ad0bf516be2d7817e8db3005c14b81a300b617ec36c818118f215342b48c2b018a198e1be81810c6e2e9c605866302391b662fd821509611b060428b5484ef117c13b4479901611e40bf450f8a1e313a357c5650955078e357895903c623ea357c1f110c111c620582bd08e11a9643880908d3312f45bc4243853605c40bc8c2b0da22df412144c5801a1312276c423059213b457d413581d204d213bc27703b5068e03081a30be1090e1448292834717ec25680c30bf61a6400b813d043a30b441e824300c221bc0d181af0c3d090e00b8699027a021c0308b7d010a06042fd81cd039e062c082804b0026062c0828061002e1894437885d04861c5c14746998bf612b400b85fb052e11b423586a48d0f160437982c68ae70a5c146857308d613bc3a5463b8aca0a5a312c54b0e8d188e1148ba68c07013416445ff830205622fdc0610341090e00b85210a5a090a2fbc55304e6097a2c4c75d10b9090e0c58105049e08542b1421b8a4616220cfc19f02da230c1f5885c820315942f485211005018610d810104862c7403045e989120a742ecc46b0aca11b429085d189de158a106c29d041a083c02385ee834b011c0d2400f801a003a18ec26909d1086e121821b09590b461bd826f0ba1086e10d86e104870404612421f8d6230a210dc21b0202005c1688297051e075423a86370bc609bc08085d90202090c2e8821f063a17a22f1c29d013e0604578817f0096069452c80871855090e10f82430bc517be3ae81a48bb3087c2f7433b866e228a0d5c8a306762892080c1ab020217640c981970bee2edc58a8047163a320c2e345f7835604043e285d88beb114c2f3c50907e104060d586e10201003e003800e8b9f0f3c3804101802e0a3c13788110356122408080fd039605e410084b08203173c0c981008bcb0fbc0ef4101843e04022e7c09f0356005c14b88110302016c14781d703aa0aec064837a8403153410045c386fa0d6c1b2837a8b6b09dc1474245848a17da2d7c38b0ac5040608085f48987130c1ad450d8a1a0fc22cbc33106762162190c0dd0641164e3f687f5065e1fc22c4c52f0ac5160621182c68ae70a3414b852d11f232da277c4f309de0fc22b8c2a5024e0e4a22ec45d0ac5088602d8090831f08840c7456b8d2a083227ec45707e11316008811087c305fc1bc8595022203741ad438b86da0dea15dc29d03be11e415d41e789fa051409c81e685a309d403c8868857709d40bf42b78a4214b42b142a397220772002c03900090896586853e843b05bc0be80c683fb2a7c23b41b386262baa0c6c6eb0e0a11da0b1c845016a02c43e7412d8aca03fe10a84aa81a3087c2fc4061843615aa02ec1a516a629640bf4017802e0344168807100ba00a4030808c801f003c654406180c204b402e801701a20b44038809f15e2058c10880ff184904b6068801700ba07f425681c5121d017610e801701a20b44038805d00c204b45b7818d189203f42568b890bce32fc5c6843703660ada10ec05d1209063603086e3025b034402e81fd095a04b410d879f120a02dc10e85e4825b034405781fd095a125c00b805d0f3e2434482812d031a0ff42c98aa8825b0344168805d05c2333409641fd83fa0174612821d838623d20fec0d100c2017448c818b184a064c0c7c2450c75034600b806101a207f43fc818e83fb2bc40fe418f80c2034400b821d080a089424484a70bb203f422b818f0d11089610e840501a2018452d8b05041908760688061039a08742f380fc843b034403081fd188507ee0b9816d02b5034600b806101a207ec2448bf518222c7405e81f283f7034400b806118ae2fd46088bf5005232a414e80bd163e1a2436f812501b62b4c23a40d180c2005c0688405084207ec253821d011e0a8c05582050b42089415d896083f7247c068c0170fd201740fd84970f3e23fc482890b003a02dc1fc81bd0b02240466682e101a107ee00b846500fe01740308c570f3e241448580b7093e17fc58f81d103f50b7e0a5813f02fd06ce23082df03660e2c2308ac7036625b414242d180ba1cc215dc05d056f1e7c3d980b70c050a8e2448b150daa1a2409084c4843b027c36a8489163a2d7c262868883fb027c36787ea833b027c14e80870242111440c819d009611e44be41f389122fd40148ca9053a1a2436f812514b2036c38d82850a9612c20d9c07108c22b1c15b82de835708843284017802e01743958bb500c20a7406181ab0366) (ReplayFast.packedGroup 6 0x7ce24b80c9163a0a8c0f98303015e07ac00b892b04d200e40d68c6a8607032411541f383d6005c0578791125609a40138aaf0b1e16442b785ad06060bfc1e982e1184607cc4a342a38e8a03260c7827719922c94578890f1516159460f80c90ca6193c53f860e84d3005c1344277840220540c782a31516027c2b282768547030c66482a289872b4460c87d48953103c1574483809a1cfc0bf4479802e1a4c39081f50da510d6269865284d311e44d6422b802e32820fcc269082507ce3be8a8c831f08ac25681f3039a07e40c780af092e06a400b88d9086a013c00b818b020a3334243868d16621aac3128455030213b423b8091081600bc27c443591b2267c3dc899507f6006c54b422b890607e40f9818f015e06a40e1822b0fd2005c46c89310f72160c4c9422b8906070c0c78017035207cc0fc80af126226843dc803918d62c244c941f9818607ce02d8059031e125c0d48017045602ec2d784ad0fd207cc0e0899f04ca0a6c3688b190d1a07e446c8435132507ce11585af095a1fa405d80bd00b601640c780170396062c08281f309861b4458c868d199a266446c89931286265c254899489872c740c58105095a189426141f383e61c622d7c1c7090508ae02d8059031e005c10089df180e0c4c22b85af0baa189424181c115e22dec59f88c300220a1436880f3045619dc5bc85428be3005c4cc45d5838a2bc437745af84ca120a2a1c8d909f3268c11f88748907063c1444319979e1752189c01716fd0a2600b897e848711ac2368aa10ba1080600b88d9104607d44d041d78a42114c23b418f848608040c78b1d03ae073c0e6818b020a2d7c61684ad0c4a20f418985650a6614dc2368677096210545d78247051213341468085010e0c6400943138316041441e8637034e091c602426d8c9a18b4136863e83af0c4c2538243043a10e421781d708ee1bac27284f883af0c4c25284a704021fa4121821d086e17d41898537175e090c10084a503ae0dea189c243086e08040c78c2d043a120c2a685690aca0dec14b8181010e031c64c836f06262e9a241cc2d16be087441e8b890e8a005c53984af0b02120c4a38a9d0c8e0b8c4a489bb03d6237a23cc01719190c26114828e8487016c1008c37031e0c2412184ad017602f402c8479175e150c25885510dbd150e2568479175e02ec05e855f18ee05fa254c06b089e12a2121c0bb017a016c02c81cb0316041431284ad163a30dc0bf85430aca18dc0d382530485150e0c581050c4a12b458e84150da2094c61f43098402150c1848baf08f305545ea430980b6080461b8543094a129c0e38439017602f400b830908ee114c38685ae8613150c25282010fd210dc299837b06fa0c240a784788a87071c0c78413802e1a0a100c0c300b208040c780170826175431285f10ad22fa45d78c7b0962160429b8ab908a21ad432385430ca517c620985f1090e31e425881810c7517c62f8818f0402104c1328c2b0baa016c02c837b06fa13d438f8677052e198c36846778aca11b41e345f1831e171a2eac0170dfe2e0434944798a6e2bec188835a882b062c08281a70de62932209c18f002e071c33c427587f20fd44d64201831e20520fcc413082e10541638932831f005c0e8827508ca063c03f81f8831f030c13a818f08ae071c0e08af10f4e30ac13282010d36097a0c7c479039e11e40c7809f0dc209de0628181052d063e02c847904ea072c22b87a704ee2f3c615818f0987069c3508a4c831f096c0c7854d0ab2295223cc27508ae2f3c21c8437094e12941f880c3038a1a4413b88c3079e2fa41bd427584ea2bc423c8a8b183e18ea23cc1c5095910fe1eb866884eb09d4256431d95fe099213ac27503860c746108bc10cee09bc3b6837a863b09d40e380c284eb09d42564293817a1a2a13ac93d063a2f04137827517a20724149854d0aca0a5c616818104b6175218ec05b17a230840388bc1017a02ec33b847906f50a4e61084ae83c710dc252840507e229dc22a858a831f13bc12d4101880a11da068c17914e20842030c0791861017625e84c2802f005c068403f8be2005e00b818f1849005e01f818f00c2005c02e829d013e2bc424481e3080a1b3c06180c511e204040c0829285a301e40ef41e380c201740648b1d007e063c00b8cc903c60c745c882d103bd078e01f80c280bb063c433403f807e063c135403f83c6027c14e818f00c2005c38d843f0302021409e808700ba0844578803e80bb1084025805c8e37027c202895115ce084221fc1e3031e018400b871b088500fe01f843e8e3718ec54541e3802e078c384c14f043d078e38481e28ae70a642b9471798b22d7a384c061031e234c253807f002e2c24380c6350d331014664844113ee11da0f1c1e3031e2994030469787b2193a345c0bb0fc2138a286c4070a3a221a284c2890a12143233ac407097a13722eac42110b91736375847289d3101465a85cd0a5a1484443406f805e01ba0d1c405149d06865928744831f08540d181a10d22064c0c5818e8347018400b8437042a068c58484e9030205540a78baf02ea0dec2ea84a70bea016405d86c08beb05545d7837b027a053c0428087030230b464c883d115e0df40098afb06261a641ad45d580c2005c0d184e902aa2ebc1bd8b09029e05d40428087030217d402c85d48beb))))) (q (q (q (ReplayFast.packedGroup 6 0xc9e19382328eb3108c1f846e79212218c09887fe8b2f050c522413f829604fc37345938b26165c41d884e8eaf05cc0be84cc8c2b003443443d787ae020630480810c291d561a98bc48dc71b8c58d475186d201220b1c163016a02dc3c1474d9046266405987b8844b1594112474b80ea23223a3c0d711411cfe10a84ae8e7b2c34542473b93462684289899c8e6b1f9c059887a8e6700dc2fc4731802e00dc3db81c9197501de03b82dc8c5f0f64317472b8a0a0a3218bc31715991c9e26b84d907e10f0e00382c8809301241e1472182a2023a12ecccd04b91c7e06d82328e371e043e48986884f20c41f8425d919e0b0c4f2842704b9084e24982128e3300dc04742138156084a33fc4210cfd1c5e3e0879903ea1dfa388c017130d1c3e0258b2a8ddf027c46146dd8dba23d2367c0db04690c361a6830c8c8b279c1744449869a2eb210ec3d50c9d04a6094821c8233040c08c42f385e61122094c011025205fa2e8c5250a3217420a6c5db14d105060b886ce80d305340a0817e801f018c01b800f053a234c007870d046e003e031803700d202f44b588170082011405d80290c8a2e440078037012220644528bfd088610cc3774303860624e2371c51d10611b7e01b86e311a518960a4813d02fd095e14d80db04ad17361f28b0081b7036c312433b8b9a11d20d5c1ab11460ce419d46bb8a0a20c2094c25f02521e6a22cc45905ad0ca643b832910f9161643c8585136d19ae52484c1064f037c06d83270461120e40a826f040106de11c897280d3005c034826b112a222a034c1b700d21b7c612406980c6277c6158c070d760f440c08c7b04d601a436f84830cd621341bd836912fe0adc14b466b85c22e0c0b287930cd51aee135806914de171a335c98111ae260c497866b156d185e46b8873047225c222ec4950979116622c845c8b3308e44bb4585847e2372007c215001e234a034c01700d206de36f8442825f09ac142406980d21b7c135848280d322540344083836e239a034c6df04d6260446b8821130a1aec0348ab70b32161403180af0106171c144812f0c2e0a344c8826f0ec91c0647086f390f608fc4e341b7910208fc4ea4027836e1d8a00fc027003d174614d85d08d77009c3794483931e261c35d898c80470084241401f803e008c3f641e182420782335ca83103919a603e88148c571eb43274627930221cc198898885f319a430282f90cd517b618c82b7062517ae2f6862b0bda17ac31346ff95860842379c0210ff510ce30f84330ca1173620585250b9919661f2865880d7261c4978983128201ac4c246ef936624dc4e1894f00d626e236fc03700c51b5e44088e7047225e2367c16b02ad1ad63a88a328d43005c4a6469f802e251a102c017191d067e102819e8d37005c61d41f7802e07da1e2c5670ef504661e28118850b21cc46b823f132107a642f886d03d21f9a116c22d050902b6056817e8d27236c4d681f510491a3600b885f110607d43f342f58cd2198417a86048d17237446f88bd11c201ac463468390ee236c11c89748cf326bc46d823f10ed03b632480ed0c99198e3d486488cbb194c30781350c990cee196833b144518ee58481ce8c4b037c0bf42798532011413c461b874a194a301c22f123a08c20f0c07903c106ae51281ab1442228a2fac37b079f11b42b28afb15420f3a2e7cad118462cd22d9c5cf0ac516ae14d8565048612ba0dbc0e70b6506c60db88d70f3a06c445f41b78e1e16ac0db87aa8bd3021404380128bc71d5448245d584e622822dec10d0d8116be14b897e8b5b155429f45a793e223d40dd87c68b4b1cec14b459189ea0dca278c48d0f461ada266c4230c05063e19f84cc806f00dc0c78189802e23640c4861e8507049c1c74125850e049447c8282843b0a6c52c801302fe037c12f40cb824e032a01bc4f1006e08740c7826b0f9513c60c7861e89b712f426d4483804a1f8a13cc58104f2120a216c4f10859160e4c08985131625c44c4861b11ad15ce41984f991d607a44a944d5938e21ec11e8976806f13e401b8c2b0912063c3c985591722319426a4037806e087425885650c6e30ac603869f031e2e442b985a5165e178c14b4573806e063c3a68ad915e22dea27cc0bd006e1fa40c78717005201fc5c8896b0122205c0a78634864f0a640bf421d843a00dc202818f0b4d087601b832709f2053c03f84a7031e08742538bd30e01087610e869889f30c9c27c8037094a1c5c20286b10ae60a3227cc037031e1a245be828b0bd22bc45c78cbc89ab16943a6444f802e209446d81e912890c9e01b89df094e063c34c4037806e12b207dc02f01f50c1e4ab88f503d627ca181c017165a22f217fc249022107ce1fd81f285471c441bd41f3803607ca13bc1b50dad07ce0dd8a96837f0b8c17f83070235032600b8c9e806f09dc584801703e623a4064826901922c740c782a3165600dc0c581f3085e005c0578303037e31aa181cb1d0f22005c3cc406b889e01ac17185bd113d0a8e0c780c913b60a8c61685a503f107ce0f980c9163a063c210877704ed07ce18181f30192063c057865d002e09a449c8403007206b42be832709aa2f144eb430381922c74181879104550c0e064822b054709dc4ed818f00520a8c5c88a590b490a8e064818f03f107ce0648b1d031e09dc0f984210eed) (ReplayFast.packedGroup 6 0x70400746bb8b661caa301c5651885109e2eb86b70c050d16203834b084e0d12358c3bb0d030ef41be46578982111229dc53b0d5d149e649851b87760df2213c5270a3612f421343c385560ab41f283c2899b0da426645f797de17da0ccc265033209aa2fbc06102b11796190817e8b7b072c00745ad8b7a291a26dc1a9001e1f2a261cb57001d09fe13f832688bf14c426d44498aca101c28c846b094a1afc2134443892629a42ed820e87c30ef4356815b0516175a15dc1db102908c60ee85a4838b016400741a1801e030a049c00f018d008e11782310022179200fc01f0045004e01b8013001e07140e3809316de1a443158215130d024e01b8577112e004c00781c5038e06843158413012624f20d0c1a110a9004e01b8577112e004a110c221001d095e22480648027061401b844300b6071c2bb845f002602ec1bc8413051201c415d4013806e110c2bb845f038e104c1b880bb030a2f4c01b844300b2016c0e38577038a2f440388b2517de004c04886911016095c1dc8c7107c1117e0c28be91562230c40a43938a9e16b2192c5630496195a02fc77f00bd0bde1f886bb17dd011e5f58047034d0ac632885f905ee191a151c04516e9051e0a383ce8147028c434424f849e1f62138c5070fa5014602880c284bf061453e406f88be0772028c051006e00bc138806f03862d7c61682a3043e0ea423a808502a21e14378825e80df09c402880370546087c0378475030205441058c2d039a0f4452080370f050a8e1388051043e02140c0806f005e30b460f80c7075228dc361869a84e31c24028c0510185024e0508b6f0ff1014613887f5006e15dc02881c30126225c1328b5f185a0ea415187d10d350a8e56882a281271fd401b857700a20614158809316490ac601b8577112e1a6a138c0510fea00dc2bb889703862d7c2dc86b104e21a6c3e8862b0bc509c66168b5f006e15dc3408b09030a2ccc5d685cf153a15342a5839301c60c9462040e3864a0de2028c0c30fea070c0288b09006e0df41bd868109d20994087848d04e20ea407182b10516175c35642b186f612341be828d04de0ac41b1835b072e0872158c03710a21d24315874481c70a3c14b82290bd101460c28b3309862c2401b857704ca2a7402885f706f2123435b80e318aa17a415882968bef06141b88a7d051e202414b8b2106b6021c04285e91556296406e85f7013e230c3ad47f980e22d6a3fac1cd04ca091c3f64787848e0c9a1c4c38906e21e1a13dc24904f51fce246810f04f709ec0bf47ef86e231523f6c017004d1fae01b862a86cf0d6c1b188b6847b119c11e432186ce0c8229dc54f0aaa14ea3f1c26f0f791b0e46186c30b61126e24d8ba48fc3119c4d0472b88460b22333c99b133a264c3338996865f27b44fa832f13d101ee03d82da8d9f14e4395854084f701e413d85e50d9d1f6e342836e84fb029c13e47d99122158a3e9cb7b0b491f460e68b6f14d51f3e44988f68f870e7c4e04129853604a211ec9d712f608f444147138e26236c1fd89aa8f5b064c5b7478b8f161eb43e1416182c20d6a3e6c2150be60a742b140f98d1e03e20dbc875036e236214cc29911f1165e047802f0b2d1e4e3bc838e8eb31bac3ac44f388162ddc26e43c989e60f2226dc40b09b5182e1d2860a81631f6c42b80b1138d03e601780f88c0f181c304477781621fba05ac777016a1e4a0f4c01703d11a4e00b869284870a6c12143a9907a13fa186cbe50751035606a830c8f93159c63945d58a9617520a3c48f028d0c5e1d9831688f30c6423c419f82e6067a104c45b0411130e20f84c285770aec0ee419d810a0672368c29b0da1090e2b282428a1b14a428641e3806e078a3afc0730ebd17562aa85d48cef19dc256415d96a6057208fc4c9023e31f23c2c0f101de004a320c88f13de04c441c40b5816e02d43c2450b8306142a109c4570c822cfa0a6c14d04250f5e1eb882a8f3b1e7449d40df846608c406f8aca8e47159c1d687228d8f1b1c03e42098412230a3e3c70501ed1f1651c89fc8f7b036c117475782da1d5a3dac89d121208fc50d47b38536092c37547b18b160bac24782c88f5b08fc3cc47ab814a279c2c5479f9472178a3cec86b047e22f23cbc7b1102602cc4a547938f7a02cc4164333939221fc19989d08e6f1cdc13247918686326a3c4c1450272205a3c1c62b13b91e0600587b48eff20041bc477d849609cc2b146fd814a0bba14cc299045d0ea637e83a88e9b3334162c1cd04d5082e2b38bac81572c4c10540a798de029c05582c48417082c66683e50f2d097e12f8264864b0dc4192416382c61d32237c57708dd1dee28c8525110d15160d782470a8a009a3bbc9c110a602c43ec416182c2009a13ecb130bb609f23b6cca5065a269a012c01d004a1e222e4c91104d5117622e84e0815b093c132404b80960934056420b962633342e489a904151d9651c86108ac3158436d47638316041212fc4c901f2296406b825e84ff0924125827f02ee05fa17eca390ded029605282fc808f011c177471f8c1e216c32546f78bc620dc4ee459d85de02942ce41678a9e059a378c54d0ded10b63788774828f0afc216413b828e04ec0bf44c980122f2224acb7114a213245c3427f82fe09fc3674125824a08c424a8656824b0a1c0928173092a1c7a3aeca670321)) (q (ReplayFast.packedGroup 6 0x11b40198bb9039a073c15780070aca12c41e386e109ae3184123818e809303d41de83b7072e012401b8081090e085453b83d681eb01242b28033035203d408284b0823717ec0e6410f982e0732082c037092e121c10a810514ee2d941b8871e820b269441589c30d5224d207ac0370316020423d84890bf2085c316408180661a8a024c04901ea00dc04783bd0fd205d2024c037011e0ef4236846b0aca01242428487042a1c9c122814f027a05241dd87e914ee0f8426a4049806e023c2b283bd06de19dc019c037006601240408c2f006602041a58049006e1c846138437080a023c0fe8b770772043c2f14081809201fc01987e5006e1c8431a8c27086e101425284a708be0de41e7818d09ea09941134049806600dc0248081053604140c580fd04ca072207ec7810ce102060198049069a101425284a70102035c0c6859f0531020625284a7006601241a6845f086e101404083f109fa2bec0c680fd02360de427a82308237054c14a40fd94da143c1e04081806601241a68379086e12941e78b76809300cc3f284050092005c2278729132501260198049002e118c3f387fb047e20ca024c033009210140f287290be1012618c8033086e101425284a7002e0634231804907e213f422a81e909f210042c7859b047e237c463811b05c61d4446e403380660024202800d01fa10dc2538081046e05dc1f884fd15f611542b8839f02de1bac00b81e5133201b41c5862482ef129421b808116ee03f42fa816f802e1c52040c037080a10dc0fe80330012004400680fd094a29dc08786ab0dfa2ddc18c84ec806703f421b8405094a129c01b803303fa05bc0be83ef16ee09140bb82dd010229dc1b9858b08221a143ab4081806e023c00b882b07b202020bbc4a7080a10dc0be83ef02de03f4252817682fb00dc019808f080a10dc0fe80fd09fa0794087c1e302fa09c2024c01708f21204013403381fa0df401b8405086e03f401983f109fa1154024810f01e203bc3d582c194ee0792024c0fd080a10dc0fe8033009205d43fb8afb160e170a138c7f7006e10dc20283f108aa129c0f18a7702e605b426684108093101421b83f101fa1fa41a7804903c601760b9816d02b1012620282af0016129425389fd0c221ecc14c4033806e101421b80fd094a129c1f78b77062a091416e828b0092077c53b827100ba1fa415789e3000e00ca138c10f03c9012625284a70822132c2c5804906c60b0425e817302da1e14309417782ee098e342837a806700dc21b840501fa12942538033011e1fa403f803707e20df41b787850c6900ce07e82630066057c3c2837c806703f41be8263086e10141f8831504e200cc18884770fb501760ba805c84e303f41bd4263886e10141f880fd04c609c424a831106f5125607e837b086e10141f884a5094e00cc3ed817708ef0b1c23b8373894a0adc16e84ca84e3098c21b840501fa129425383730066179c1464263886e1014253816f08ee0916393867e82df0df407ecb65006e023c25284a707be101421b816f01fa0de412282630b66115c1894263880a07f2122c4a707be05bc07e843716ca12941bc83cf052d08c613289d881fb2d9401b84a707be05bc131855301fa08c421b840516ee023c27e831284630ba43e440fd894e0f7c0b7816916ca10dc20284a5052e11ac57d85ab0902099407e823104e20024157805c81fb00dc5b2808f094e0f7c0b680fd0b76062c38d824486df1fa4090805c84c7101421b84a707be05bc25281fd0ac505de1528177153108de3b484a5094e098c1748236860f18542b542638ed212942538675046f28ac45582370ed2245c11d89e113f6284c06b88370efa08ca11bc769097a120451589e10476245a095c35306fa04ac03241a582f2096c0d24121811e043e1a6810f02420eec5b284748243043c017808d069a017c60d814f06a604845a781670d5629dc11b87030ded08de1a6835302ce2d3c2b2874713b90486087802f011a01cc02f859702f2306c0a7835316ee11d41118a77046e048437b423780be165c0878637188e1e42087c02f011a305c039834d00be165c0bc8c1b0286053c1a9810f16ca088c53b89dd092a1d6c1298730821f0d4c0a7802f1836017c2cb823706e2043c51c849513b908de1a9814f192600bc02f859702f2306c27f834d02862d3409b859506f60f7c183854b0a9e093460988a70be61cec3198b490c85089e26389f482f705442a0405f80fe297c113805f04c6005c392823b0e1503d601b8105031603d40bd81cd09fe2dd20bdc0f5020a062c11b80fb8b7a1cc207ac03702f6157c0be855102de156c0178c450b161c841ef837d06f60d0c1b784ff15a1017e02f8237002e1c3202fc105031603ec5e1876301f60d4c5e18407020a062c2ad802f039203d402f837d07762f5a3b1c013039103ee5e1876281eb00bc07a8781002603ea3b1c8890209112600b8807105a07d44e740fb817a02ec07d87630b790bae1a88b5c85d3102c224877a85a3027c049415797de0b440ab42818472207a090c121092a0a02104c2e904120baa3c1c05104d51dfe02881ce84ff120413f44c5898a1d2a3bac54d04960a623adc87100e2092424a413f89fe04fc04740478e9e2e0c023459d8b3a1dd233fc1fd0a7a11da0fec45303f9074e0e987968c2b32f430a867e8d7f) (q (ReplayFast.packedGroup 6 0x158a0bfc05f02fd076602f85e483a3017c2b28503106106fe02f8a850a021c9a037c33700dd06d666186fe8283050431541af845a003a0d6c50703bd067e2b4818e82eb12b451c40e580be291204ccb8300fa0822037c33501e9015e00b8874803708546248b1f007d006602f8174802b00dc00a86ef0aee005403f801903a207da00cc0170036026c04f80bb013a00540d681d1014200dc00c87c10f7e1eec24c87b900de073430e80990c51006e1ff83fb13a5006600a86ef07d6005c05d809f013605b40b980e5033e006401c8939044e01bc0e78a410d89006600b801501ca067c4e2801b0136027c05d809d035a02bc02b80190af5067e04f809b03b2005c05d80af033e2664137806f12ee24d40da82390ed6269443d814f06b201920cfc01b0dde0fac00b809f013605b40b980af093209dc0f9819f0d8a2654498822714f2073a0cfc09b013e02740d68037059a01be02f86ef07d6027c04d806f014205b401b8227033e06bc0e740e580be026c04f80bb013a00540d686ef07d601bc0ec8017014205b401b89d3133e09bc072803b007226cc49b82cb044e067c53d81af8efe093c29482bc835b06a437681ae81cb25e40578c6b0dae08ec4d5814f00ca0d644ea40198ade006c00a86ef07d6027c03e8017014202bc0dd80570afe174c00c89bb0d3a16844da401980361bbc1f783e7088e027c04e80bb013602bc24c827708d2017c00b851109a613743bf86ed1275005600b80bb0142027c0b680af0e8a08ac00a80e5040a006411387a307d61a7c01d81ad003606ec0f98057093215ec2b7869d153a26ea0d6c015013e00643d1869f02da089c1f5874501ca081400b80a1013602bc47488c7093206fc16d88de803302ec115874501ca081400a869b002e02bc0d78271082e00e40d688e9118e31ac24c83f50d9a112c13482770b9600c41f18ba70032217c1f980d911aa12e447141ad807202bc00d80570af6161c36d824103f1039602f8015017608ac3a280170142027c04d816d02e600dc057870f04e200e42e7869f01ca1a2c00d81ad00ae15ec2b7889f129207ac4dd4271802e0c0a072c43d05b5005605d822b013a0284057801501ca09a40d4801704e200ec568869e81cb2c2400ac05f0d36026c24e81a9013a02ec050809f02f205cc05781cd039e1dfc00a85e905262bdc53c80e4852708ac34f803b1762005c389863104d1005602f869b017608ac10281a9002e027c0bc816d02e602bc3528293002a00c434f85a30e2609a401d835d054215f2149c1cf039a29e42d2427198d618c420188e880bf005c02f86b304e21bd4392823f0da509c638582390da5017e02f8478848f026c271800e848b005c2a1423786960e72045cb33011502c605880b3016e20ca0dac039036a18c2118c62b0776183a101c47f040508be26084070ea613720b8c17102d605e406d8249159608ba116c05f0525089e168881a844b017c2cb4221806608920cec5670339085e2b48a72840f15643ba401f853e007a0f7c5570ba9011e01b804680970a6c02541e98a521b8a0f3c1810d81078e2f6881483c3102c2e841dd8eba20720eac7ad04c906762818c84831f12c401984ae83170c6c1ba41758e960772068c1db03be03443a54141806e29da08fc7ef155501e60288260808f11d4023818500f20b4403c8047013e115c44b829d03161dfc5f480c180e222c2023c017008d01861b480a6808f01e4030804700e208840608707080a09ac071c4db0c3d030614e818b00a2073c48f81c8808f01e4030804703aa2db43f5828d1331011e06180790342301c23a809f053a119406083e501c6124c5c187ad16de011c2218bdf06d21f1a071c6470ca20bcc32740c18342030c27188691856301c04f845704c603040f781b28183141414e849302ea0adc11686d480f311d4383811f08ae07745c880c100f201f458b818b002201841f4840d028207040c787a70cde099424680e2831f103408f845703ba062c0608b3f0a0a004403e806102ce084c29e856706fa19bc1b382f10fd6178a0a0c11f08ae0774060818b002201840a0866f0db9050620683e90026115c0ee807900fa2c5c59f8505002200345e7852d0f4e19bc2de8a4d14f6038e071837a818301840608afd0a6e084c0c5811f001e05040e086dc8283004c29b829b0b7a092c38282150a85047e5be80c28183115c0ee80110a6e1bec109406188ae060423a806116fa07840ee8b3f183a0a2c564834d0991018623a8bcf0776030403083bd023e1644382411f813e0eec0c082070fe60dd2030c0c1013e11d45e783bb0302115c0a08061181a05fa060c475013e2f3c0c0818b08ae047c06081410a4214b414587bd04c22b1c43485f7001200342648351169617bc36f85828283027c23a81810316115c5c981670d12067410840c181820604344819d0516059c34840c1813e2f3c0c0845701822e4c261801300b205fc2ff81e706da0adc13282070b79047e04f8475179e0eec0c0818b08ae14dc1de8897031e1dfc02d805916ae0dd40bf86c11546047c0a0418f88ea1c0c29b809f179e063c344808705be0d7c60a8ad2831f003c5cd418d813e1bfa0c5c40b0e0d05f632983990c9905de206857882eb2dbc2158b8282df11d4381868f0dca023a082c0b30bf103d600b88848103023c41140498092) (ReplayFast.packedGroup 6 0xee07b803b003224f207bc01d00da03dc2f9801901fe0a2c4bf40ff877603dc00e806d0be628e438182de81ef006404e801d01de072c33d81ce81df00cc39e406d80da006410a8489003a0eec51c898680db01b404e80ef01ee31b454240f780da03bc2b280f7013a0eec024856b032e0c441bb40f78a0a2f32077c019003a0eec51c871080db0274036856501a312240c7406d80da006400e83bb147227aa036c52f0a6e054c00c801d07762a2c3e24019803a0eec00c80f705160344036852f0a4628e40978215064a1842036c0ff01ee03bc068806d0032027400e83bb17da04e40ac81731866083c0c9835f0ec904e60b6888d042104be00c870081ff007406885f300320eec51c870081df034407b828b003200741dd80ff0a4214b42ac80ee81ff034407b8521003a14b43e683d881eb086c39e86ae80db006400e80d101ee0a2c0aa80ff00da04bc2eb80f50272183459e81aa827307fc1ad40f581ee0a2c09785d701fe05540688019003a0eec09c86ad0bae03d417c8700827301b40ff412f80321fb207fc0f7077631dc18d40f781a2006400e83bb0f3d03be19287648083010404e804905660074347856515e61d7c25f80170ccd034604e801d0aca00641dd818f042a121c057ca770e0101062b2809d00821cf4586880c8083159429d88bb0955006600e801900820eec0578c8b0a8102be1ce8b74808300642938019013a054c020873d008200640a98bed028a0a2c01d88150aee0342020c09d003200ec1458145039a0994408824d0532205200cc09d003a00640578145027205fc02080ef063902be00e809d015e03bc0e682a307761e04132879117f503be01981a2808301045ba40af813a006400e83bb14820994222824d033604ec0b382430e060bf200cc01d02f202741dd8225015e00cc235856502f205b437084b10032121c16040af8776007451c8179044a02bc0a9851f0a5626643e689dd01ae081a057c01d1486005c1ec409d815e027413580ef03120a2c0a7814502720adc07b817f06da171c434869504aa0f1a07bc18905160274057814f04d6171c03ac07510d103be1dd80ef0d02059a077c0af04d6027400e83bb0516053c07785c7001e11442ac801704b227fc6658b6f036217ac4c340ef802e2dc43b340af84d602ba062c0170b0502be04e803b1279028e43f88e5047e274204ec245051600740978c430bc20854301809d01fe148419d82b70ad6083421480a2813b04bc00e8c43042a1784122828b013a310c301873e813b0cec183409386461ea2043c76d0652329200ec181003a301c062809f010e056460783b5051609b2043c181003a031404d81a10186016c6038209146e111404f8c2b07c20eec14c80170c5e252a01dc14f02f50076049801d008e005200ec093010e03dc5d3809d02f2007452e8ad1030200dc1dd837d03660ef45a680ef0606170a00ec093013a03dc01b801d058e196400a401d812602ec1f083bb003a1fa400a401d806e006c4e189b1134a1eec00e81bb11c1007600e83f9007602bc2be86c90b45024e0fc80850302024c06383e109c6036c222822d17fa07043e741f98302024c0638059010a021c0fc8b57045a0eec1f185b9077a0dd21f1c1810126031c04283e109c6036c11687450a66184207bc18101ed0f860c083bb07c20f8c07bc0a10126031c1fa813d02aa01640508085010e060427181f901ba1ec407b83f087eb01640508085010e06041168b5703f216e43d883b507e32a6c3a483eb17b90f8e1dd87ea87c3031405087ea87b314cc145870305be0eec51c42df8ed6238441b86f283a7153c03d81d285af005c2b94035984e0d3401a41d388aa121c16b8a9d14de121c01b81e514ee2fdc14b407b88aa00dc236853705be08542438489090a31a4537807b153a10b44b685090bf218b431f8c1703a50b7e0c782df09610f5e2a58565180909c630d860e821b101c13883f081b303640178b03026e050c2f48ba7021a05fa174c2e908dd0f460048b588003005c00043338a963012196c215031d0cae00b8284839301440e440bf853600ac01780be800b22f447187fb11be2354002879881eb0ccc196887d065603d219cc215041e17ca0dac19703690cb6199832d0672273203cc1e50e5a215202fc05f00f105c602f817081a3017c068422f80be08ba1e7c05f12d10f1e02f84c48783017c3bf43a980be1e0a174c05f05d1051e02f8146873b017c3c4413f80be04fa1ccc05f0d750d1602f83448717017c2d6405180be014217bc05f05ed0c9602f832486e7017c395427b80be09ea13fc05f04fd0dbe02f86c286cf017c22e435f80be1f8a190c05f06410d6602f87588677017c2ec412580be049209dc05f027507a602f81e881b7017c06d406980be01a20f3c05f03cd0c6e02f86248633017c22c431580be0cea188c05f079d0ade02f82b68437017c10d430380be1432179c05f0d490bc602f868685c7017c27442df80be1a6216ec05f09d90b4602f8580859b017c2c442cb80be0ea2150c05f0fa9013602f804c853f017c211429d80be1d8214dc05f11710a6602f85b0852b017c3a0429380be221a13bc05f10e109c602f84bc849f017c1e8422b80be20c2113c05f0901037602f80dc8413017c40b420580be14020fcc05f154507de02f87f683e7017c25941eb80be)))) (q (q (ReplayFast.packedGroup 6 0xcdc00b88150112215436385f9000a02cc1404025803200cc052806f0d1a00d422483370c91006603480af057a006406a81c300de00d40198037002e06dc047808716ca05045b78a73164a0f5a00cc037003200940338239016a01a421c8bd903e225c2033c06f0073005c4394025804a005c46b402580de029401a801711ca217c19b86490172005c3cc81c3117a00e4052806f004a217c03480d511aa033405a83fd006a239419b82a70b1e15b403385b700660d0447183810972033c18588df06ba0dfc16c821706f502d603780690066035400b804a80df04ac034c035006600dc00b806908921a8447289d1133a2cdc11f887e80d300cc01a873d00d210d435a4069816a00d400b80ef014a06a401b808f09fe2d94034806f032a19242c7828502c20d6c2c381c304822ef43ce81910b0903be00b8033006a1cf447488eb0a26194a06ac0350ede00ec11040af806e0062052c0a5016a00cc01b80170d2609a4347899301ce19e43748682814b02d40198037002e1a4c1348877005e306a034c03702420df201ac0170066276c06a834b067a0d3401a8069014a121c10b82b906f502964ed8037015e15a41d5831880d30d2c1a6803708221c0403480a519020eac32e40a588220d2c1a681410e0101a61db8a76806b00cc06a8437006e043c01a856514e603ba01ac437006602d406a80b901ea311c1a5834d0222049401a82e700d2150a01ac03704460d2c1a682850a86099401a828f04520292092c34d0696009a088c037067a2e24623810f090e0efc1d983950602061c1c3817e81eb10dc01980d501ea043e10b8c3481ab0df405a8569031e043c26f803315160cb41ee8217086e044456882c306c60a8400380d50cc5044632486530c8e13444de8c530cd1043e1be8003075a325a05bc735016e1dda07fc88301ef275c11f88e8816b2c2458887710cfa151c52e8009016a00cc5c489db0e7a03d42b483cb190212bc6328297062503d601b80ef94ee021a05ac033171200dc39e80b9085e085c05a80ef01ea2b340be84fb0ce503d61cf829102c503be3038acd0bbe182c30440b5842e00dc05a83d50c1100ae0158b75073a03ca05cc1c7006624f401b86d8810f005c4708033006e032442a8c1b005e021c38040ad8d6e0992044c0170e2d021e019843713b6238443d822f0b3101060148c1701121634020401180220f9420384d904ca290413580df0496092402c805b010e04a40c2837c810f016c0508ba7181608a42138378802300ec056808709821414591818d046a00445a1869a810f00ec0568087017202f410040b9817215340568087030a05ac06f84c109c20d04117837b083e24a206fca41058902e601d80ad046e14fa056c08702d605a401d84c10a4a146402380df050e092c3d985d706b21f6c0c2837a810f00ec01b84c1015a02e42928519008e021c09287b3006e11ca05cc4c1015a00ec34d80b902f200542418298817309ec33540ad831a027c3c3408d84920a64311827a810f279c050827e807714a429a8087011a2eb401d85290a6a02345d68037010e14742608c71015a279c1bd837d0b820a7c605874d04b902b626c837c813b220c43681ed0fcd023629980190006120c1464087979609bc299826508250076260840f069e138200cc08f000702340018019003a0eec043828b015a09ac04e84ad001e1f2c4c385eb08262db433240ad8032000c0f48086813b310c0f4812c811b00642998087851209ac001c0190006102c29985190a4a14c400e808702be0c4c22b808d0982292c27e81e1083610941e4810f18c902360018457003214cc28c8525088a084c0ef808d03d62eac264408d88ae102c2ac84bb036a13f2043c0170032000c2058533003a0eec043802f015a13fc3478225011a044405c868508d60272056c019010e000c00e802f081614642928225011a02e412880ac81730c5402484c8815b13bc12a846b0526072a04eca391331021e0438b4f002e00743478003003214cc3cd81b6810f0064001840b0a3214945be868908ae111426084fd05ee065c1e488fc809725ec4748239110500ee1bd84f500d900060008548800700641dd80030096007401d84cf147213dc272899900db14a428e81ea8097000c00e8c48800700ec0014043815a073201dc03b0086231400e83bb009628e442a404b8ab2081424482ba8077010c01d841b0032101c2aa854f0ab2012c0df829280970064021804b007601b42038a3480db0e4c0a7807f042a006400e83bb0d1e314c3d786cb010e0bd433080b90c09010e00c803b080e14d4021814b02a21a6c00c8c2108b6055c32b8ac28097006401d8407090e2efa01dc03b0032123c24587270a3500ee00e804b00761ff2025c03b0396012c46289ff102900ee01d801d077605d442a404b8032010e29a82008077085400c801d077600ec1cb83b5077a14d41ab83550d1e1b2c0218c21027e05c40db4043891228e44d289bf10f60cc421f403b803a0e4c09e814900760104408403b8726052409e801d0086073401d855c808700741c9813d029201061048c828077073457f827700950066358806d0032027401d80f501ee159407781cb039e010c02084150676085414240418082057a07bc03b0032007403680f681eb00ec00c801d00da02745f6854115c603d407bc5f30509) (ReplayFast.packedGroup 6 0x238426786f3130e133c3b5899907e621540f2845704de06b403a8b71028a09ea035c06b11c21bcc035876b079a26641e8807880d701ac095887a80d7039c01dc8e110f6266411c8977098200ec55d82bd10aa30f4064405b8ac2171202cc6010bba17f4269851680631014057400d802e00340458013131e2634018849900af00dc328400d801a003c02c805b0062050405082650da203ba018c08b001e016c01b8017138a00c40018466806321544178744803323a411d897a801b00c400c800d030a003c02d826500ae313417940578116003435f803104ca0614007805b0e6e2ac404688148063006412f829701160804007805b006e0244038809480330034007805900b6006405d808280332fa40c28173013600641dc809705390066001800d0d7e003c02c805b04ca1cdc5ac8ba70612142a006c00d011624f2006c00f00ae0064006818500b201c405d85e900ee0374018806b0b6a202414885db018901ae0458013006e126c3284057801a0a5c007805b030a00640358057013b03a4307406b943e07cc07980d302e6027c1b740198032022c006806b052e1f72035c01901161f740c2801917d2091c04b809b001e2ac45ab8c7b001a016402d828f013a2a241ed83af05b2005c051827304520b44166806a8147022c00b800d006e137c11e409d830a0f7c2ff854b146e301204bc3b902390066006800f030a016405d8019012e0ee42f483df00ce036c1994097801a00dc14b8095803601ba00cc0bb001a003c009808b00b2006404b82970129025e05d81e706f1025601b805709361862006c00f030a022c02c805b0006159c12b8095051a22cc04b85a50076067436783b718aa027445880bb0b7e09e45ae8003001e004c02d800d044e192410a8626813b022c2b38003012e095c307801701d2027204bc0950006159c12b878d0fda025429a820a812b0254060808b0401025634d808b806e11d400180ee80ef138c05d80da80e7192c08184e7172e133c182835a80bb0fac1f380ae80ab08ac057403d800a09aa000c33f0692000401b803d02820dc45b28b410ad205a402a86470c1e19342fc864b012e046202ac793072200242aa8a5d092100f60008349067e001c2438ccf05de00f40b983910aa605e40038864807b001c000848705de104403b83eb07ce02bc00080070822121c2ce84ac800300f40008a38807b00040038141007a059201fc739072100f62ac8031000e30ac432400180620dc4000864b0206045402980c28003001c1588b8305c20dc432885f90c9618b45cb84e700aa025423f800106c212d401e4031807e2c2c5ae833f0062001c045807307d22c24006803f13f22c2c5ae833f0062001c1f3808b00ba01cc0078059050631d401b82eb09522c2430880270c7a0504307849f04be196c09a865e801b003c05e80bb064e036c35b84e304ee003412985bc80bb0c3454d800f00ba0164093408b807e0bac01884a9065600fc03980bb001e00c402c80838da20992039c6d9007f2c2401f863b0f96187a02ec391071e155403981650ef100fe01884a90752017401f837a80bb001c59e833f015900fe0188913006212a4584805d0df2172406f803f004d017604781830062001c52f81fb02b606645a9402d81c223ca006cb8f05fe0bca003c00d000e2c2c1f28c4707ce2cf43f48c39006203342a384ad00ba011406a82cf017a302c05d81e7049e00b409380cf01962fb41cf405d801a001c3f480cd0106151c02e808b0fbe06e43eb408b8a8e020c06680070fd2003402e84ad017228e41e0861e80bb12b449287a5123623a451c8919037a0f04310400d8712001c58583e5167a0dc416480a9001a035462383e7187200c452f808b0636060c1fb83df153602fa003c08301e2001c1a482a91652005c4e5400794be151c00380170145001e07f840d055e001c07a805d0a5a14841b982d106d20adc1ac84870e05017607a80ff081a0abc0038b2914be03c40eb810f08ea18dc1c682c9058e0dc41cf805d0445043e22a840d055e002416d82e5000e075c0bb852d073103d62a38a5f0f6a043c0af8057047e03d4425410f82be1b9c30740ff94be020c2a3801701fd03d6098860e81e30d8c19f83c28197020c2a38a3112460bac11f88b4805b0284022802d052a079c06581270e862fb410a87c28107151c04180f505520aac1f282ad000e0b241b18c9d01e103d61a880830a8e005c38040f19152245411f8a2881df183c029811681af08fc3fd40d597720f945ee40bf8a9e162a041c0bf019a0d442a3801701aa020a067cc47019d035624c80cd08ca12b432840cf808a2f74605837114720a540658742819b102420f80ae817f151c59e82ab055a0aa464e8b1116ba0f9400382c906c602fc40287a1124202cc24c87330ca102fe0fa8859047e1fc205cc547145a02e41a8823f115902e615582ad05520f940038be3144d00f610c8ab30406113401e841903ba15d42188a86816b000c23a40af8882001421d40a582be183a044c41f0101021e13181ea81030e9c0028b1a80df01bc01b8ac1010101be23a87e080d31904307406783022d342f4815f01e2057201ac005095900ce0238b1e804b035c397401f800a073200cc065030202fa002c033003224f4052806f0032007c0348035017200cc01b81c301aa1a3401283410892)) (q (ReplayFast.packedGroup 6 0x24e2015c2670db5001e00380528053001c0154021800e010200dc0070561005600387808027001c65d400d811e001e02b8015006e00342338006801b00543294007800e003459980170026003401b864708fa12842198051099e145200ac007001a2ccc003825f078a01d401b80ed0461004e05182890026010c00b801a8027004c014800d0041004e021802d002a005c014800d185a004c2098289063610840388c87003616bc3c685350a52043430b834708c2160a016c00d039e00a602180e30022005c00d897e800f01d432780070439009e01b80630015007e120805a801f000423a400b800212b2002c035000300240138569000210140028055001e002c0fe4001804e15a400084b1006e2b04047801700ea007c24388270052074c4114029802e1e544144001804e2d9423183bb16ee32042b48abf00020024324802915ba054c19740298012009c640803707760004324802916ca118c5bb8569157e005c018802d0d1e0c8c2d4402d8012009c03a8c81006e0eec000864916ca118c31b8b770ad22afc0c18033005a0c7c08f81d906ca073c0d240338f1e04142c940318f02024a014c037004e2d9423183bb16ee32042b48abf0002005c00487310f0203f41918662804f009c01b8075003e01e431b814100da040424382ef015216745c1800901f621440d3402780ea007c0a08487006e01e42ce806d08da15942818086803f00dc004801f199a1cc46118772803f009c2798009003e00dc0228b750655007e0148005003d00a6018800900521e8c39840298012018405580a716de0dac529825b00122db413785a70c3d009e004846d004e121c0148731009e2e6416e4029804e121c2368045001e001402482dd1732051c1bc40278aca00dc0048ccd0e62011436c8b7505e20b4428f8068804301ec0e74013802600440e4401f8012073a00dc28507e61d9a008c0110102106c02e83ed068a02242e680370416026c34b401180be02041f687550022020420d805d07da0d1404780968023020400185cc8017108439840098036002c0018011006e008422b8b7d11862dec38e80090816005c00f803b0282060c64085f9182e0a6c01440218016000c5bb8b79002e008421a82d68043002c01f80270a85006e010801104d6006c068402183aa09aa00fc45700fa230c111401b802e01fa005c011001609ac024856500ca00dc047818f042a2b0432480eb0fcd002e1358011000a00dc24b81a908ca002c00f8033052e005c4c9899f1046008402c86a7003500ce38c8010803f0044135819f042a0a5c037401b926207040b1400b881a09ac0088895151e0abc5bb801f00161ae414b84dd09450046019807704d6022c0288043008e024423885330022006c10f81b68087003406140338066102c23a806700860134019840b08ea010c03383bb00ca1c8c25185e314820ac40a6806a808700cc20684750776019c02182150a6e102c2b383df007605a432a82b10c920dc4042874f148202642d24043806611d420282b700e6010c1354073806611d415b8067081609ac0e08781011a081c39b40678066102c04f403380ce028423a85670a6204ac2a38b0508e61154176803300e60d9a050c067013f027c135406788ea019c1dd808f0e0e0c4a033c47508e61c1c58285670a6e115410583df02da0ce42c58066813f0034028408d881a02161dd804d05c60edc135811b00e70dc4039404d8f92141422983b702ce1bc41dd826b011e099402681930ad501360ed81e2805300ec3c580b70166035c0584027804e0a14014865902de00340288261158a013430f4029806e1a3c047820703de000c0a481f716ee08cc12480e50052037a03fc569011901ee00282e880ef28e403a406d87ce0fbc22a864480571e04015406982be01a2018c41f0061017e04085cd083a106c036403f80be00fc1bc405f80be0482033c2b10075017e1a9814f02a204dc0338085035e0b2c085805e807f04ac01f8121010a06bc1d4403f8256053c0a88137028600bc5ac80f9007e036404281af02fe014404f84f100bd014e51c803a807f05ac01f404d8a8a1f2a01fc1790715001e0038397014a01dc03d804d0c1e140c08b80e9022604cc029864b00fe0c3c01f407b84e20136003807707a6050405080a5072e048c0c0807b05aa01340b28555062e02b40e280c6809b0e5c1e98141014a001c050804d00f7162c2aa8b26809b0604091804d056a05041e782d5015e02b4325810709d618e203bc007014a0f4c0a08077024601ec0b2874305aa06040268397015e0dd2056c5e9015902be1e780a10212079c056407b87a60e5c052800700ee048c2aa8acd031601ea056c181053a0bea03dc1810282028419083ce80ef183c1d18648800f02941e98141072e28e4003807b0c920e8c03b407b8a06121c5b4807b05a6135c39381d10ced01ee2b2853900f614f2003c3d3014a0e5c32983a50742183c324814114720dec09184870cda0c3c5d9838f0aa6152c16a82b90f0a0afc1528383000e0e12052c17d0c9a0e6c03b40a38a8e297c195409b8282059451c4097802e12dc0524001802e00ec20680010555025614780030519024601b80b4811b050401d4063800a018a041c0170f6d01e651c841114ed01de001860e80eb005c01d406b8be6150a01dc06b00ea271c1a9803a80eb) (q (ReplayFast.packedGroup 3 0x1a009c3b117520252008c0090509001e002828500120674003400b801600443e08029134100464c780150022274c005812b13ae080440a88cd139e004c4d683350032120c012801f004500560058015131d00464c7800b0022275c00c80150402120c04a4015807e00bc384882f0d35004e52f800b9106002c4e9801101ed002e4c7804b1482220c00587c1002609d44d686bd0b1e161c217898f12720734015401391d2220c11f804b003a275a005c88311d208fc02589d71342130400a8021090608d2002c00b000a009c0098082801700f4005400180ea000400d4033800200c600b8006805b000c006401f803e) (ReplayFast.packedGroup 2 0x2003c00b800b000a0006000800301390006000803900120004016868c8003000c53a800100c9001600284668003001401880030ace0edc3678003001a001c004800106e209f400b80110a0e25ba003c3b10a06001c3e480330a81001e00b80130686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20055 : (runProg 6 (evenMask 217) (s20055,get4 s20055 0) p20055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have u60 := (R (R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102) u124 124)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u28 := (R u32 (R u26 (R u12 Z1406 12) 26) 32)
  have u30 := (R u32 (R u26 (R u22 Z1511 22) 26) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u160 := (R (R u32 (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s20055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6908 u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z7690 u30 30) u104 104),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,(R u49 Z2549 49),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u22 Z261 22),(R Z7092 u88 88),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1494,(R u63 Z2826 63),Z6007⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z7239 u30 30) u82 82),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R Z2054 u38 38),(R u127 Z3152 127),Z6298⟩,⟨⟨(R u79 Z786 79),(R (R Z7502 u28 28) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2300,Z3357,(R Z6719 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6947 u28 28) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z7755,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,(R u113 Z2624 113),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R u79 Z335 79),(R Z7127 u30 30),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z2881 u64 64) u184 184),Z6071⟩,⟨⟨(R u79 Z647 79),(R Z7280 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2133 u97 97),Z3212,(R Z6394 u88 88)⟩,⟨⟨(R Z965 u81 81),(R (R Z7520 u30 30) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2360,Z3649,(R Z6758 u82 82)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6983 u30 30),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1341,(R (R Z2697 u100 100) u124 124),(R (R Z5676 u38 38) u102 102)⟩,⟨⟨(R Z401 u104 104),(R (R Z7177 u30 30) u82 82),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1809,(R u113 Z2947 113),Z6135⟩,⟨⟨Z707,(R (R Z7399 u28 28) u88 88),Z707,Z707⟩,(R u108 Z2165 108),Z3228,(R Z6531 u30 30)⟩,⟨⟨Z1004,(R (R Z7548 u88 88) u104 104),Z1004,Z1004⟩,(R Z2399 u102 102),Z3745,(R Z6804 u88 88)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z7041 u28 28) u82 82),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R (R Z1441 u76 76) u90 90) u96 96),(R u113 Z2745 113),(R (R Z5789 u38 38) u102 102)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1977,(R (R Z3015 u90 90) u124 124),(R Z6198 u82 82)⟩,⟨⟨Z723,(R (R Z7437 u30 30) u104 104),Z723,Z723⟩,(R (R Z2214 u44 44) u171 171),(R u127 Z3262 127),Z6607⟩,⟨⟨(R Z1075 u81 81),(R Z7614 u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u49 Z2514 49),Z4769,Z6883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6914 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R (R Z7698 u30 30) u104 104),Z1171,Z1171⟩,(R u113 Z2570 113),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R Z294 u86 86),(R Z7100 u104 104),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1499,(R u127 Z2841 127),Z6023⟩,⟨⟨(R u79 Z551 79),(R (R Z7244 u30 30) u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2107 u33 33),(R u127 Z3163 127),Z6347⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z7506 u28 28) u88 88),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,Z2338,Z3505,(R Z6731 u82 82)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6951 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1273,(R Z7822 u104 104),Z1273,Z1273⟩,(R u113 Z2635 113),Z5289⟩,⟨⟨(R u79 Z344 79),(R Z7152 u104 104),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1758,(R Z2906 u104 104),Z6098⟩,⟨⟨(R u79 Z658 79),(R Z7292 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2141,Z3216,(R Z6406 u30 30)⟩,⟨⟨Z970,(R Z7527 u88 88),Z970,Z970⟩,(R Z2370 u38 38),Z3665,(R Z6765 u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6990 u30 30),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1370,(R u49 Z2706 49),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z7190 u28 28) u82 82),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R (R Z1815 u97 97) u100 100),(R u113 Z2956 113),Z6162⟩,⟨⟨Z711,(R Z7403 u88 88),Z711,Z711⟩,(R u108 Z2173 108),(R (R (R u63 (R Z3247 u31 31) 63) u64 64) u191 191),Z6555⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7553 u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3773,(R (R Z6822 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7051 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z2774 u38 38),(R (R Z5798 u38 38) u102 102)⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z7213 u82 82) u88 88),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,(R Z2024 u104 104),(R u63 (R u60 Z3025 60) 63),(R Z6210 u82 82)⟩,⟨⟨(R u79 Z742 79),Z7459,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u108 Z2223 108),(R u127 Z3298 127),(R Z6638 u104 104)⟩,⟨⟨(R u22 Z1082 22),(R (R Z7633 u28 28) u30 30),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u113 Z2527 113),Z4778,Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6930,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),(R Z7710 u30 30),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2593 u82 82),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z7108 u28 28),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R (R Z1549 u90 90) u96 96),(R u127 Z2850 127),(R Z6035 u82 82)⟩,⟨⟨(R Z562 u76 76),(R Z7255 u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2112,Z3177,(R Z6367 u88 88)⟩,⟨⟨(R Z941 u17 17),(R (R Z7511 u28 28) u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,Z2344,Z3633,Z6742⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6957 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7851,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u60 Z2658 60),(R (R Z5478 u38 38) u102 102)⟩,⟨⟨Z365,Z7159,Z365,Z365⟩,(R (R Z1762 u97 97) u100 100),(R (R Z2910 u88 88) u104 104),Z6110⟩,⟨⟨Z689,(R (R Z7309 u30 30) u88 88),Z689,Z689⟩,Z2145,Z3220,Z6447⟩,⟨⟨Z976,(R (R Z7532 u88 88) u104 104),Z976,Z976⟩,Z2380,Z3692,(R Z6779 u88 88)⟩⟩,⟨⟨⟨Z139,Z7007,Z139,Z139⟩,Z1377,(R u113 Z2727 113),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R u1 Z426 1),(R (R Z7195 u82 82) u104 104),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1894 u33 33) u38 38),(R u60 Z2977 60),(R Z6174 u82 82)⟩,⟨⟨Z715,(R Z7409 u88 88),Z715,Z715⟩,(R u108 Z2177 108),(R u127 Z3252 127),Z6563⟩,⟨⟨Z1023,(R Z7563 u88 88),Z1023,Z1023⟩,(R u127 (R u79 Z2447 79) 127),Z3811,(R Z6836 u30 30)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7082 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1479,(R Z2801 u86 86),(R (R Z5810 u38 38) u102 102)⟩,⟨⟨Z503,(R (R Z7220 u82 82) u104 104),Z503,Z503⟩,Z2029,(R u127 Z3061 127),(R Z6222 u82 82)⟩,⟨⟨(R u79 Z747 79),(R (R Z7489 u28 28) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 Z2269 108),Z3320,Z6691⟩,⟨⟨(R u22 Z1089 22),(R (R Z7640 u28 28) u30 30),(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z4803 u36 36) u100 100),Z6895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6939 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,(R (R Z7717 u30 30) u104 104),Z1192,Z1192⟩,(R u49 Z2610 49),Z5175⟩,⟨⟨(R u15 Z320 15),(R Z7118 u30 30),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u127 (R u79 Z1595 79) 127),Z2871,Z6062⟩,⟨⟨(R u15 Z622 15),(R (R Z7275 u82 82) u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2119,Z3208,(R Z6379 u88 88)⟩,⟨⟨Z951,(R (R (R Z7515 u30 30) u88 88) u104 104),Z951,Z951⟩,Z2351,Z3641,(R (R Z6750 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6971 u28 28) u30 30),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u26 Z1296 26),Z2686,(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z7171,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R (R Z1787 u33 33) u36 36),(R u49 Z2932 49),(R Z6126 u30 30)⟩,⟨⟨Z703,(R Z7318 u88 88),Z703,Z703⟩,Z2155,Z3224,(R Z6494 u30 30)⟩,⟨⟨Z983,(R Z7543 u88 88),Z983,Z983⟩,Z2387,Z3699,(R (R Z6795 u30 30) u88 88)⟩⟩,⟨⟨⟨Z173,Z7026,Z173,Z173⟩,Z1389,(R u113 Z2738 113),(R (R Z5776 u36 36) u100 100)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7204 u30 30) u82 82) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1919 u97 97) u102 102),Z3008,(R (R Z6186 u28 28) u82 82)⟩,⟨⟨Z719,(R Z7432 u28 28),Z719,Z719⟩,Z2182,(R u127 Z3257 127),Z6587⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7567 u28 28) u30 30),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),Z3866,(R Z6865 u104 104)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7086 u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1483,(R (R Z2805 u86 86) u102 102),(R Z5963 u82 82)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7235 u28 28) u82 82),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z2050,(R (R (R u60 (R (R Z3096 u28 28) u44 44) 60) u64 64) u188 188),(R Z6230 u82 82)⟩,⟨⟨(R u79 Z751 79),(R Z7498 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z3328,Z6710⟩,⟨⟨(R (R (R u22 Z1100 22) u30 30) u150 150),(R Z7651 u28 28),(R (R (R u22 Z1100 22) u30 30) u150 150),(R (R (R u22 Z1100 22) u30 30) u150 150)⟩,(R u49 Z2544 49),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R Z6902 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6910 u82 82) u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z7694 u30 30),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,(R u49 Z2551 49),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R Z269 u38 38),(R Z7093 u88 88),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1495,(R u127 Z2834 127),Z6015⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7240 u30 30) u82 82),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R (R Z2056 u36 36) u38 38),(R u127 Z3153 127),(R Z6302 u28 28)⟩,⟨⟨(R u79 Z788 79),(R (R Z7503 u28 28) u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2326,Z3359,(R Z6720 u30 30)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6948 u30 30) u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1198 22),Z7758,(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u113 Z2632 113),(R (R Z5276 u36 36) u100 100)⟩,⟨⟨(R u79 Z340 79),Z7131,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z2883 u64 64) u184 184),Z6079⟩,⟨⟨(R u79 Z648 79),(R Z7288 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2134 u97 97),Z3213,(R Z6395 u88 88)⟩,⟨⟨(R Z966 u81 81),(R (R Z7521 u30 30) u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2361,Z3651,(R Z6761 u82 82)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6984 u30 30),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2698 u100 100) u124 124),(R (R Z5679 u38 38) u102 102)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z7185 u82 82),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R (R Z1812 u97 97) u100 100),(R u113 Z2952 113),Z6139⟩,⟨⟨Z708,(R (R Z7400 u30 30) u88 88),Z708,Z708⟩,(R u108 Z2166 108),Z3229,Z6535⟩,⟨⟨Z1005,(R (R Z7549 u88 88) u104 104),Z1005,Z1005⟩,(R u63 (R u15 Z2411 15) 63),Z3746,(R Z6805 u88 88)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z7042 u30 30) u82 82),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),Z2750,(R (R Z5793 u38 38) u102 102)⟩,⟨⟨(R u65 Z452 65),(R (R Z7209 u82 82) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1978,(R (R Z3017 u90 90) u124 124),(R Z6199 u82 82)⟩,⟨⟨(R u15 Z731 15),(R Z7441 u30 30),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u108 Z2217 108),(R u127 Z3263 127),Z6615⟩,⟨⟨(R u22 Z1077 22),(R Z7617 u104 104),(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z4771,(R Z6884 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6915 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),(R Z7702 u30 30),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2572 113),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R Z295 u102 102),Z7104,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1536,(R u127 Z2846 127),Z6030⟩,⟨⟨(R u79 Z555 79),(R (R Z7245 u30 30) u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2108 u33 33),(R u127 Z3164 127),(R Z6350 u88 88)⟩,⟨⟨Z917,(R (R Z7508 u28 28) u88 88),Z917,Z917⟩,Z2339,Z3506,(R Z6734 u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6952 u88 88) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1274,(R Z7829 u104 104),Z1274,Z1274⟩,(R u113 Z2636 113),Z5307⟩,⟨⟨(R u79 Z346 79),(R Z7154 u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z2907 u88 88),Z6099⟩,⟨⟨(R u79 Z659 79),(R Z7293 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2142,Z3217,Z6411⟩,⟨⟨Z971,(R Z7528 u88 88),Z971,Z971⟩,Z2375,Z3689,(R Z6767 u28 28)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6991 u30 30),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1371,(R u49 Z2707 49),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨Z406,(R (R Z7191 u30 30) u82 82),Z406,Z406⟩,(R Z1817 u97 97),(R u113 Z2958 113),Z6163⟩,⟨⟨Z712,(R (R Z7404 u88 88) u104 104),Z712,Z712⟩,(R u108 Z2174 108),(R u127 Z3248 127),Z6558⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z7555 u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3793,(R Z6826 u28 28)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7054 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z2781,(R (R Z5799 u38 38) u102 102)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z7214 u82 82) u88 88),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,(R Z2025 u104 104),(R u63 Z3037 63),(R Z6211 u82 82)⟩,⟨⟨(R u79 Z743 79),(R Z7472 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u108 Z2224 108),(R (R Z3316 u96 96) u124 124),Z6659⟩,⟨⟨(R u22 Z1083 22),(R (R (R Z7636 u28 28) u30 30) u104 104),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u113 Z2530 113),Z4780,(R Z6890 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6932 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1181,(R (R Z7714 u30 30) u104 104),Z1181,Z1181⟩,Z2594,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z7111 u28 28) u104 104),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R (R Z1550 u86 86) u96 96),(R u127 Z2852 127),(R Z6046 u88 88)⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R Z7263 u82 82),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,Z2113,Z3194,(R Z6371 u88 88)⟩,⟨⟨Z948,(R (R Z7512 u30 30) u88 88),Z948,Z948⟩,Z2345,Z3635,Z6747⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6958 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1285 u81 81) u90 90),(R u60 Z2665 60),(R (R Z5480 u38 38) u102 102)⟩,⟨⟨Z366,Z7162,Z366,Z366⟩,(R (R Z1763 u97 97) u102 102),(R (R Z2911 u88 88) u104 104),(R Z6114 u88 88)⟩,⟨⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R Z7311 u88 88),(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,Z2146,Z3221,(R (R Z6450 u28 28) u30 30)⟩,⟨⟨Z977,(R Z7536 u88 88),Z977,Z977⟩,Z2381,Z3694,(R Z6782 u30 30)⟩⟩,⟨⟨⟨Z141,(R Z7018 u104 104),Z141,Z141⟩,Z1381,(R u113 Z2731 113),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R u65 Z434 65),(R Z7200 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1911,(R u60 (R u26 Z2978 26) 60),(R (R Z6178 u82 82) u88 88)⟩,⟨⟨Z716,(R Z7410 u88 88),Z716,Z716⟩,(R u108 Z2178 108),(R u127 Z3253 127),Z6567⟩,⟨⟨(R u22 Z1025 22),(R Z7564 u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2454,Z3813,(R Z6837 u30 30)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7083 u28 28) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1480,(R (R Z2802 u86 86) u102 102),(R (R Z5813 u38 38) u102 102)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7224 u82 82),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z2038,(R u127 Z3062 127),(R Z6223 u82 82)⟩,⟨⟨(R u79 Z748 79),(R (R Z7490 u30 30) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3321,Z6695⟩,⟨⟨(R u22 Z1092 22),(R (R Z7641 u28 28) u30 30),(R u22 Z1092 22),(R u22 Z1092 22)⟩,Z2541,Z4810,Z6899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6944,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R Z7729 u30 30),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,(R u113 Z2621 113),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u79 Z328 79),(R (R Z7121 u30 30) u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u127 (R u79 Z1598 79) 127),Z2872,Z6063⟩,⟨⟨(R u15 Z634 15),(R (R Z7276 u82 82) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2121,Z3209,(R Z6387 u88 88)⟩,⟨⟨Z952,(R (R Z7516 u30 30) u88 88),Z952,Z952⟩,Z2352,Z3642,(R Z6751 u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6975 u28 28) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u26 Z1297 26),(R (R Z2694 u100 100) u124 124),(R (R Z5614 u36 36) u100 100)⟩,⟨⟨Z380,Z7172,Z380,Z380⟩,(R (R Z1788 u33 33) u36 36),(R u113 Z2940 113),Z6130⟩,⟨⟨Z704,(R Z7319 u88 88),Z704,Z704⟩,Z2156,Z3225,(R Z6495 u30 30)⟩,⟨⟨Z986,(R Z7544 u88 88),Z986,Z986⟩,Z2390,Z3701,(R (R Z6799 u88 88) u104 104)⟩⟩,⟨⟨⟨Z179,Z7034,Z179,Z179⟩,Z1390,(R u113 Z2739 113),(R (R Z5780 u36 36) u100 100)⟩,⟨⟨(R u65 Z446 65),(R (R Z7205 u82 82) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1920 u97 97) u102 102),(R Z3012 u124 124),(R (R Z6190 u30 30) u82 82)⟩,⟨⟨Z720,(R Z7434 u30 30),Z720,Z720⟩,Z2187,(R u127 Z3259 127),Z6591⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z7571 u28 28) u104 104),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u108 Z2492 108),Z3868,(R Z6868 u104 104)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7088 u88 88) u104 104),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1490,Z2806,Z5970⟩,⟨⟨(R Z510 u90 90),(R (R Z7236 u28 28) u82 82),(R Z510 u90 90),(R Z510 u90 90)⟩,(R (R Z2051 u36 36) u38 38),(R (R (R u60 (R (R Z3097 u28 28) u44 44) 60) u64 64) u188 188),(R Z6231 u82 82)⟩,⟨⟨(R u79 Z752 79),(R Z7499 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z3351,Z6711⟩,⟨⟨(R (R (R u22 Z1101 22) u30 30) u150 150),(R (R Z7669 u28 28) u104 104),(R (R (R u22 Z1101 22) u30 30) u150 150),(R (R (R u22 Z1101 22) u30 30) u150 150)⟩,(R u49 Z2545 49),(R (R Z4860 u36 36) u100 100),(R (R Z6903 u82 82) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6911 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1167,(R Z7695 u30 30),Z1167,Z1167⟩,(R u113 Z2568 113),(R (R Z4869 u38 38) u102 102)⟩,⟨⟨Z275,(R Z7094 u88 88),Z275,Z275⟩,Z1496,(R u127 Z2837 127),Z6019⟩,⟨⟨(R u15 Z531 15),(R (R (R Z7241 u30 30) u82 82) u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2083,(R u127 Z3154 127),Z6343⟩,⟨⟨(R u79 Z793 79),(R (R Z7504 u28 28) u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2329,Z3380,Z6727⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6949 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1251,Z7765,Z1251,Z1251⟩,(R u113 Z2633 113),(R (R Z5282 u38 38) u102 102)⟩,⟨⟨(R u79 Z341 79),Z7133,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1736 u33 33) u36 36),Z2886,Z6091⟩,⟨⟨(R u79 Z656 79),(R Z7290 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2135 u97 97),Z3214,(R Z6398 u88 88)⟩,⟨⟨(R Z967 u81 81),(R (R Z7524 u88 88) u104 104),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2364,Z3661,(R Z6762 u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6985 u30 30) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2699 u100 100) u124 124),Z5688⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z7186 u82 82),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R (R Z1813 u97 97) u100 100),(R u113 Z2953 113),Z6155⟩,⟨⟨Z709,(R Z7401 u88 88),Z709,Z709⟩,Z2169,(R u63 Z3237 63),Z6539⟩,⟨⟨Z1006,(R (R Z7550 u88 88) u104 104),Z1006,Z1006⟩,(R u63 (R u15 Z2417 15) 63),Z3756,Z6817⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z7046 u82 82) u104 104),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z2753,(R (R Z5796 u38 38) u102 102)⟩,⟨⟨Z455,(R (R Z7211 u82 82) u88 88),Z455,Z455⟩,Z2015,Z3018,(R Z6202 u82 82)⟩,⟨⟨(R u15 Z737 15),(R Z7442 u30 30),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u108 Z2218 108),(R u127 Z3292 127),Z6619⟩,⟨⟨(R u22 Z1079 22),Z7631,(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u113 Z2525 113),(R (R Z4774 u36 36) u100 100),Z6886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6916 u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1177 u88 88),(R Z7703 u30 30),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2573 113),Z4886⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z7105,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R (R (R Z1547 u86 86) u90 90) u96 96),(R u127 Z2847 127),Z6031⟩,⟨⟨(R u79 Z556 79),(R (R Z7246 u30 30) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z2109 u33 33),(R u127 Z3165 127),(R (R Z6354 u28 28) u88 88)⟩,⟨⟨(R Z938 u17 17),(R (R Z7509 u28 28) u88 88),(R Z938 u17 17),(R Z938 u17 17)⟩,Z2342,Z3613,Z6735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6955 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1280,(R Z7832 u104 104),Z1280,Z1280⟩,Z2645,(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨Z349,(R Z7156 u104 104),Z349,Z349⟩,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z2908 u88 88) u104 104),(R Z6102 u82 82)⟩,⟨⟨(R u79 Z660 79),(R Z7296 u30 30),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2143,Z3218,Z6442⟩,⟨⟨Z973,(R Z7529 u88 88),Z973,Z973⟩,Z2377,Z3690,Z6776⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6995,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1375,(R u49 Z2718 49),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R u1 Z414 1),(R Z7192 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1892 u33 33) u38 38),Z2961,Z6166⟩,⟨⟨Z713,(R Z7407 u88 88),Z713,Z713⟩,(R u108 Z2175 108),(R u127 Z3249 127),Z6559⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z7556 u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3794,(R Z6829 u30 30)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7068 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2790,(R (R Z5802 u38 38) u102 102)⟩,⟨⟨(R u26 Z478 26),(R (R Z7215 u28 28) u82 82),(R u26 Z478 26),(R u26 Z478 26)⟩,(R Z2027 u104 104),(R u127 Z3056 127),(R Z6218 u82 82)⟩,⟨⟨(R u79 Z744 79),Z7486,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 Z2225 108),Z3317,Z6663⟩,⟨⟨(R u22 Z1086 22),(R (R Z7637 u28 28) u30 30),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u113 Z2531 113),Z4781,Z6891⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6934 u28 28),Z35,Z35⟩,⟨(R u32 (R u22 Z1184 22) 32),(R (R Z7715 u30 30) u104 104),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,(R u49 Z2597 49),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨(R u15 Z308 15),(R Z7112 u28 28),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1551 u86 86) u90 90),Z2855,(R Z6047 u88 88)⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R Z7272 u82 82) u104 104),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,Z2115,(R (R (R Z3199 u30 30) u64 64) u190 190),(R (R Z6374 u88 88) u104 104)⟩,⟨⟨Z949,(R (R Z7513 u30 30) u88 88),Z949,Z949⟩,Z2347,Z3637,(R Z6748 u82 82)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z6960 u30 30),(R Z87 u82 82),(R Z87 u82 82)⟩,(R (R Z1286 u81 81) u90 90),(R Z2670 u36 36),Z5489⟩,⟨⟨Z369,Z7168,Z369,Z369⟩,Z1765,(R u49 Z2917 49),(R Z6115 u88 88)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u142 142),(R (R Z7313 u88 88) u104 104),(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,Z2153,Z3222,(R Z6486 u28 28)⟩,⟨⟨Z980,(R Z7537 u88 88),Z980,Z980⟩,Z2384,Z3696,Z6791⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z7020 u104 104),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1387,(R u113 Z2732 113),(R (R Z5769 u36 36) u100 100)⟩,⟨⟨(R u65 Z437 65),(R (R Z7202 u82 82) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1912,(R u60 (R u26 Z2981 26) 60),(R (R Z6179 u82 82) u88 88)⟩,⟨⟨Z717,(R Z7412 u30 30),Z717,Z717⟩,Z2179,(R u127 Z3254 127),Z6571⟩,⟨⟨Z1063,(R Z7565 u88 88),Z1063,Z1063⟩,(R (R (R (R Z2477 u16 16) u44 44) u64 64) u176 176),Z3823,Z6842⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7084 u30 30) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1481,(R (R Z2803 u86 86) u102 102),Z5955⟩,⟨⟨(R Z507 u76 76),(R (R (R Z7227 u28 28) u30 30) u82 82),(R Z507 u76 76),(R Z507 u76 76)⟩,Z2039,(R u127 Z3063 127),(R Z6226 u82 82)⟩,⟨⟨(R u79 Z749 79),(R Z7491 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3323,Z6702⟩,⟨⟨(R u22 Z1095 22),(R (R Z7642 u28 28) u30 30),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u49 Z2542 49),(R (R Z4828 u36 36) u100 100),Z6900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6945,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1195 22),(R Z7730 u30 30),(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u113 Z2622 113),Z5219⟩,⟨⟨(R u79 Z331 79),(R Z7124 u30 30),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u127 (R u79 Z1599 79) 127),Z2875,Z6066⟩,⟨⟨(R u79 Z645 79),(R (R Z7277 u82 82) u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2125,Z3210,(R Z6390 u88 88)⟩,⟨⟨Z960,(R (R Z7518 u30 30) u88 88),Z960,Z960⟩,Z2355,Z3644,(R (R Z6752 u28 28) u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6980 u28 28),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u26 Z1298 26),(R Z2695 u124 124),Z5640⟩,⟨⟨Z390,(R (R Z7174 u82 82) u88 88),Z390,Z390⟩,(R (R Z1789 u33 33) u36 36),(R u113 Z2943 113),Z6131⟩,⟨⟨Z705,(R Z7340 u28 28),Z705,Z705⟩,(R u108 Z2163 108),Z3226,(R Z6498 u30 30)⟩,⟨⟨Z989,(R Z7545 u88 88),Z989,Z989⟩,Z2393,Z3703,(R Z6802 u88 88)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z7036,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1392,(R u113 Z2743 113),(R (R Z5783 u36 36) u100 100)⟩,⟨⟨(R u65 Z447 65),(R (R Z7206 u82 82) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1922 u97 97) u102 102),(R (R Z3013 u90 90) u124 124),(R Z6194 u82 82)⟩,⟨⟨Z721,(R Z7435 u30 30),Z721,Z721⟩,Z2189,(R u127 Z3260 127),Z6594⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R Z7581 u30 30) u104 104),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u108 Z2493 108),(R (R Z4758 u36 36) u100 100),Z6873⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7089 u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1491,(R u63 Z2814 63),Z5995⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z7237 u28 28) u82 82),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R (R Z2052 u36 36) u38 38),(R u63 Z3140 63),(R Z6246 u28 28)⟩,⟨⟨(R u79 Z754 79),(R Z7500 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z3352,(R Z6714 u82 82)⟩,⟨⟨Z1129,(R (R Z7672 u28 28) u104 104),Z1129,Z1129⟩,(R u49 Z2547 49),(R (R Z4864 u36 36) u100 100),(R (R Z6905 u28 28) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6913 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R Z7696 u30 30),Z1168,Z1168⟩,(R u113 Z2569 113),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨Z284,(R Z7096 u30 30),Z284,Z284⟩,Z1497,(R u127 Z2840 127),Z6022⟩,⟨⟨(R u79 Z550 79),(R (R Z7242 u30 30) u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2104 u33 33),(R u127 Z3162 127),Z6346⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z7505 u28 28) u88 88) u104 104),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2330,Z3498,Z6730⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6950 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R Z7821 u104 104),Z1254,Z1254⟩,(R u113 Z2634 113),Z5288⟩,⟨⟨(R u79 Z343 79),Z7136,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1737 u33 33) u38 38),Z2896,Z6095⟩,⟨⟨(R u79 Z657 79),(R Z7291 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2136,Z3215,(R Z6399 u88 88)⟩,⟨⟨(R Z969 u81 81),(R Z7525 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2369 u38 38),Z3663,(R Z6763 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6989 u30 30),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1369,Z2700,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z7188 u82 82) u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R (R Z1814 u97 97) u100 100),(R u113 Z2955 113),Z6159⟩,⟨⟨Z710,(R Z7402 u88 88),Z710,Z710⟩,Z2172,(R u63 Z3242 63),Z6547⟩,⟨⟨Z1016,(R (R Z7551 u88 88) u104 104),Z1016,Z1016⟩,(R u63 (R u15 Z2420 15) 63),Z3765,(R (R Z6818 u28 28) u30 30)⟩⟩,⟨⟨⟨Z194,(R Z7050 u82 82),Z194,Z194⟩,(R (R (R Z1444 u76 76) u90 90) u124 124),(R u22 Z2768 22),(R (R Z5797 u38 38) u102 102)⟩,⟨⟨Z459,(R (R Z7212 u82 82) u88 88),Z459,Z459⟩,Z2016,(R u63 (R u60 Z3024 60) 63),(R Z6203 u82 82)⟩,⟨⟨(R (R (R (R u15 Z741 15) u16 16) u31 31) u143 143),(R Z7443 u30 30),(R (R (R (R u15 Z741 15) u16 16) u31 31) u143 143),(R (R (R (R u15 Z741 15) u16 16) u31 31) u143 143)⟩,(R u108 Z2219 108),(R u127 Z3293 127),Z6623⟩,⟨⟨(R u22 Z1080 22),Z7632,(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u113 Z2526 113),Z4776,(R Z6887 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6921 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1179 u88 88),(R Z7709 u30 30),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2575 113),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z7107 u28 28) u30 30),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R (R (R Z1548 u86 86) u90 90) u96 96),(R u127 Z2849 127),(R Z6034 u82 82)⟩,⟨⟨(R u79 Z557 79),(R (R Z7247 u30 30) u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2110,(R u127 Z3166 127),(R Z6363 u88 88)⟩,⟨⟨(R Z940 u17 17),(R (R Z7510 u28 28) u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,Z2343,Z3632,Z6738⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6956 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z7839,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2647,(R (R Z5477 u38 38) u102 102)⟩,⟨⟨Z353,(R Z7157 u104 104),Z353,Z353⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z2909 u88 88) u104 104),(R Z6103 u82 82)⟩,⟨⟨Z671,(R (R Z7308 u28 28) u88 88),Z671,Z671⟩,Z2144,Z3219,Z6446⟩,⟨⟨Z974,(R Z7530 u88 88),Z974,Z974⟩,Z2378,Z3691,Z6777⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1376,(R u49 Z2719 49),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R u1 Z415 1),(R Z7193 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1893 u33 33) u38 38),Z2965,Z6167⟩,⟨⟨Z714,(R Z7408 u88 88),Z714,Z714⟩,(R u108 Z2176 108),(R u127 Z3250 127),Z6562⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z7562 u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3799,(R (R Z6832 u30 30) u104 104)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7080,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1478,(R Z2800 u102 102),(R (R Z5807 u38 38) u102 102)⟩,⟨⟨Z492,(R (R Z7216 u30 30) u82 82),Z492,Z492⟩,(R Z2028 u104 104),(R u127 Z3057 127),(R Z6219 u82 82)⟩,⟨⟨(R u79 Z745 79),Z7488,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2241,Z3318,Z6667⟩,⟨⟨(R u22 Z1088 22),(R (R Z7639 u28 28) u30 30),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u113 Z2534 113),Z4783,(R Z6894 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6935 u30 30),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1190 32),(R (R Z7716 u30 30) u104 104),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u49 Z2598 49),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R u15 Z309 15),(R Z7117 u28 28),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R (R Z1552 u86 86) u90 90) u96 96),Z2859,Z6050⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R Z7274 u82 82) u104 104),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,Z2116,(R (R (R Z3203 u30 30) u64 64) u190 190),(R (R Z6375 u88 88) u104 104)⟩,⟨⟨Z950,(R (R Z7514 u30 30) u88 88),Z950,Z950⟩,Z2348,Z3639,(R Z6749 u82 82)⟩⟩,⟨⟨⟨Z88,Z6970,Z88,Z88⟩,(R Z1287 u81 81),Z2680,(R (R Z5589 u38 38) u102 102)⟩,⟨⟨Z372,Z7169,Z372,Z372⟩,(R (R Z1786 u33 33) u36 36),(R u49 Z2920 49),Z6118⟩,⟨⟨Z702,(R Z7317 u88 88),Z702,Z702⟩,Z2154,Z3223,(R Z6490 u28 28)⟩,⟨⟨Z982,(R Z7538 u88 88),Z982,Z982⟩,Z2386,Z3697,(R (R Z6794 u28 28) u88 88)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7021 u104 104),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1388,(R u113 Z2733 113),(R (R Z5773 u36 36) u100 100)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7203 u28 28) u82 82) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1918 u97 97) u102 102),Z2997,(R Z6182 u82 82)⟩,⟨⟨Z718,(R (R Z7423 u28 28) u30 30),Z718,Z718⟩,Z2181,(R u127 Z3256 127),Z6579⟩,⟨⟨Z1064,(R Z7566 u88 88),Z1064,Z1064⟩,(R (R (R Z2478 u16 16) u64 64) u176 176),Z3854,Z6847⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7085 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1482,(R (R Z2804 u86 86) u102 102),Z5959⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z7231 u28 28) u82 82) u104 104),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z2040,(R (R (R u60 (R (R Z3094 u28 28) u44 44) 60) u64 64) u188 188),(R Z6227 u82 82)⟩,⟨⟨(R u79 Z750 79),(R (R Z7494 u88 88) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124),Z3324,Z6703⟩,⟨⟨(R (R (R u22 Z1097 22) u30 30) u150 150),(R Z7646 u28 28),(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R (R u22 Z1097 22) u30 30) u150 150)⟩,(R u49 Z2543 49),(R (R Z4829 u38 38) u102 102),(R Z6901 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6946 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z7732 u30 30),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,(R u113 Z2623 113),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R u79 Z334 79),(R Z7126 u30 30),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1712,Z2878,Z6067⟩,⟨⟨(R u79 Z646 79),(R Z7279 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2130 u97 97),Z3211,(R Z6391 u88 88)⟩,⟨⟨(R Z964 u81 81),(R (R Z7519 u30 30) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2358,Z3645,(R (R Z6753 u30 30) u82 82)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6982 u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u26 Z1308 26),(R Z2696 u100 100),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R Z400 u88 88),(R (R Z7176 u28 28) u82 82),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1808,(R u113 Z2946 113),Z6134⟩,⟨⟨Z706,(R Z7351 u30 30),Z706,Z706⟩,(R u108 Z2164 108),Z3227,(R Z6526 u30 30)⟩,⟨⟨(R (R Z992 u28 28) u148 148),(R (R Z7546 u88 88) u104 104),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,(R Z2398 u102 102),Z3743,(R Z6803 u88 88)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z7039 u82 82) u88 88),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1393,(R u113 Z2744 113),(R (R Z5787 u36 36) u100 100)⟩,⟨⟨(R u65 Z449 65),(R (R Z7207 u82 82) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1923 u97 97),(R (R Z3014 u90 90) u124 124),(R Z6195 u82 82)⟩,⟨⟨Z722,(R Z7436 u30 30),Z722,Z722⟩,(R (R Z2212 u44 44) u171 171),(R u127 Z3261 127),Z6595⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z7587 u30 30),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R Z2504 u104 104),(R (R Z4759 u38 38) u102 102),Z6881⟩⟩,⟨⟨⟨Z247,(R Z7091 u88 88),Z247,Z247⟩,Z1492,(R u63 Z2815 63),Z5999⟩,⟨⟨Z512,(R (R Z7238 u30 30) u82 82),Z512,Z512⟩,(R (R Z2053 u36 36) u38 38),(R u127 Z3151 127),(R Z6294 u88 88)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z7501 u28 28) u30 30) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2295,Z3353,(R Z6717 u88 88)⟩,⟨⟨Z1130,(R Z7677 u28 28),Z1130,Z1130⟩,(R u49 Z2548 49),(R (R Z4865 u36 36) u100 100),(R (R Z6906 u30 30) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20055 ok20055)
