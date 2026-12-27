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
private def s28590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277149) (lf 882808886426894396) (lf 90117)) (node (lf 30239724216359) (lf 837755296490553372) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883271) (lf 120959097602084) (lf 56630687883271) (lf 56630687883271)) (node (lf 138554371817700) (lf 891794094777827348) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033517067) (lf 117658683621400) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 927841584031383596) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361361107) (lf 12818645072) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 891806189405683748) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1080977173353726030) (lf 14161191059) (lf 14161191059)) (node (lf 3825623061) (lf 1008906380142968886) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139035) (lf 828737101985349640) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 828753597881057318) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 8043735258429244735504) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393267) (lf 860268901815189512) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 1098955282677268492) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1062952873400696880) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3342701) (lf 891820485338775620) (lf 1335435)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 107758515421232) (lf 7046995977) (lf 7046995977)) (node (lf 1974385) (lf 828743700665794580) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997285959254020) (lf 783718705078321192) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189349415) (lf 15033172012) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 6272523563778688778248) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 882803388063301668) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747794) (lf 131954482544752) (lf 116558702747794) (lf 116558702747794)) (node (lf 7852236821) (lf 131955623329876) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057693) (lf 846751502105542664) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 6936777505910978658346) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 92361929850904) (lf 270363) (lf 270363)) (node (lf 8389107771) (lf 1098983321566609416) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 891789696731316236) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 129749620490288) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 945864780378947654) (lf 13221568645)) (node (lf 57728185999397) (lf 954855485616783400) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 105015306682418) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 7453376399873705295892) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 11678277678) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 117655797940268) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206597) (lf 7748299118475156291592) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 909830483788398628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598996) (lf 92368640737296) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361651925158) (lf 138554572243056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1062924286098538504) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 891806191687614506) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 11677319192) (lf 1564827) (lf 1564827)) (node (lf 16912982202) (lf 860280997248581652) (lf 16912982202) (lf 16912982202)) (node (lf 7584161833) (lf 9002857861673805905932) (lf 7584161833) (lf 7584161833)) (node (lf 3227973) (lf 8117414167024857743410) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 107212047745040) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 11275272232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 107764958167108) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 8707854076080038838292) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907429036952849072140) (lf 13826023502) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 8855392014166615818286) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 990866690986508296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 1062960569982205988) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 79172890624016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 991289) (lf 981902374564741206) (lf 991289) (lf 991289)) (node (lf 1153045214564941984) (lf 8117234002149041668108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 882806686598234160) (lf 3490073) (lf 3490073))) (node (node (lf 6509830161) (lf 1080977167783411736) (lf 6509830161) (lf 6509830161)) (node (lf 680003) (lf 1098983322371915796) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 846758097832935444) (lf 16846250155) (lf 16846250155)) (node (lf 3260753) (lf 882806687403638840) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 891816087292264508) (lf 155659)) (node (lf 88859811084653856798556166) (lf 963856087935975452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 134153237332004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 990873288056373268) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 131954482479128) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 100063611633708) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410953375891) (lf 115455701016658) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515496) (lf 97859890708516) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 7852236851) (lf 8043735281518988918842) (lf 7852236851) (lf 7852236851)) (node (lf 8191345281055680184474) (lf 74772159791112) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 9002902911963730853926) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 8855401004873196158992) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 860280996443275272) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 6789167508031340363788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 945863679390810160) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 1062957271447371844) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 10469965852) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 115455096930352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454063665) (lf 9002839851673342902292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 702640716170477700) (lf 107214597963820) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 1008919572671741996) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 8707493781512778776584) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 97863514603556) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 79167790186512) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 123709890978005) (lf 7305793433487435923464) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034801) (lf 8707691958588081111082) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 92367030124568) (lf 221207) (lf 221207)) (node (lf 499757) (lf 105012755988492) (lf 499757) (lf 499757)) (node (lf 7047274567) (lf 1062926485121531916) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 1062964968028782640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3416479) (lf 111057654382666) (lf 1105927)) (node (lf 57727649128457) (lf 1134999473395957800) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717199) (lf 882810542673657912) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 1008913530592428078) (lf 13892706439) (lf 13892706439)) (node (lf 62125695688721) (lf 131949449314348) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 9002677715489687502856) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 1062952873400696868) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 8855193839290336739344) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 8855392031758801862734) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1062924286098735112) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1062942977796210730) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 1008906378532012056) (lf 1826967) (lf 1826967)) (node (lf 16912982172) (lf 860290892853379092) (lf 16912982172) (lf 16912982172)) (node (lf 7449976939) (lf 8707754992490189996044) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 9002902918560800620594) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2751602697) (lf 981874338628845584) (lf 2751602697) (lf 2751602697)) (node (lf 837765199679471754) (lf 1080956277599633448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1098986074036666436) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135041812513980628) (lf 9003074038853966594068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 720655664502898824) (lf 14631067738) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 63225878470707) (lf 1080959576134516782) (lf 63225878470707) (lf 63225878470707)) (node (lf 15034138836) (lf 747672308155727880) (lf 15034138836) (lf 15034138836)) (node (lf 9445872513900345131196) (lf 134148203872292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 8855256889685120040976) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639513) (lf 9298239994716249522262) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 747674506507878412) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 945857082320945200) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 1080980466318344216) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 12818186276) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 990873288056274964) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 8707755016679445807160) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 103361072988220) (lf 1204357)) (node (lf 127005338443943) (lf 1134992876326191132) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436399685) (lf 1098983323579875366) (lf 5436399685) (lf 5436399685)) (node (lf 16175194319) (lf 6789203541226405904404) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 107212853051420) (lf 13624369291) (lf 13624369291)) (node (lf 59926672416781) (lf 963872580610506796) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206032956583854226) (lf 120953259155548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 108856349163556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946361877) (lf 1008926174237950042) (lf 1946361877) (lf 1946361877)) (node (lf 4094107685) (lf 119860592590926) (lf 4094107685) (lf 4094107685)) (node (lf 1810525) (lf 1098953083654111240) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 1098969576328986662) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 8855446040869469945872) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029098) (lf 882810539452432392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 765688907835981836) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 1098986069003108400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 9003002007648207601732) (lf 1409392645)) (node (lf 57727649128487) (lf 8043744272225569259548) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416439435) (lf 134148203995184) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991730552880) (lf 8117414150532183326740) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85771571798148) (lf 113260637044780) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 981901273039798316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916693) (lf 6272559592575707807752) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 882806686598234148) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 1080943082922508304) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 123159932829786) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 891787498379329544) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056881) (lf 846770195413827626) (lf 1056881) (lf 1056881))) (node (node (lf 778263) (lf 113254932512792) (lf 778263) (lf 778263)) (node (lf 8389107757) (lf 882782499154460684) (lf 8389107757) (lf 8389107757)) (node (lf 16040911015) (lf 828739302619283468) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 1098999263142838320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 129749620686928) (lf 9597689991)) (node (lf 101716168335497) (lf 9297942731852075089960) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998050958) (lf 882810542942093372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 945837291111841812) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898509) (lf 1008906383028650038) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 116559910174766) (lf 3288702993) (lf 3288702993)) (node (lf 16577650899) (lf 801715503818375176) (lf 16577650899) (lf 16577650899)) (node (lf 139105067049149) (lf 107759119400996) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 819734300642869264) (lf 10537361547) (lf 10537361547)) (node (lf 8120639543) (lf 8855446074954330406990) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 828760191729549360) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 13825064984) (lf 2214830105) (lf 2214830105)) (node (lf 4094107697) (lf 909832138022010900) (lf 4094107697) (lf 4094107697)) (node (lf 7181262891) (lf 1098955282677628940) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 1098976173398753330) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92918464454789) (lf 107212852920344) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 927837185984806956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 945864779774967878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908639444) (lf 846767993437601828) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 87970662170760) (lf 16107462768) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 8265069186607118663734) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 765686706665242632) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 129749620686884) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280084) (lf 117657408552976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416630952) (lf 1080987063925211232) (lf 12416630952) (lf 12416630952)) (node (lf 1990885) (lf 828739301008506892) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1098979471933243440) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 1080987063388209176) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 107764957872164) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788191944845590572) (lf 9002758786880050085908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359063) (lf 1062950674377605176) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1062952873401057340) (lf 1204359)) (node (lf 6715398561535624495238) (lf 8855256896282189807644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436399625) (lf 882810541734133802) (lf 5436399625) (lf 5436399625)) (node (lf 16040911055) (lf 801722102901522452) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 13825065004) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045651) (lf 1099008064269221996) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 129749620228132) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525670547) (lf 123156242038880) (lf 117108525670547) (lf 117108525670547)) (node (lf 7852204069) (lf 138552290541646) (lf 7852204069) (lf 7852204069)) (node (lf 51133398294557) (lf 828737105206640648) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 882798990016774186) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 85764859985944) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548349) (lf 945830694914506760) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 801717702841729036) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 111056043720752) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 108858631127110) (lf 4630683653)) (node (lf 31339370061861) (lf 819747494782402600) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053962173196812426) (lf 882803389875388466) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 882786896194338836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 131952334995500) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 1135023662652096556) (lf 3288719405) (lf 3288719405)) (node (lf 14832803989) (lf 6936642379230459625480) (lf 14832803989) (lf 14832803989)) (node (lf 68727329235005) (lf 1062950674377408548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 8855139796094808195088) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 9002902895471056437256) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952545) (lf 882798990822244394) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319055) (lf 123151745122328) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 76972794044428) (lf 8389107741) (lf 8389107741)) (node (lf 1108016365720617126) (lf 7231970430594467725324) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506497) (lf 6936804531906789441586) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 89619861536784) (lf 9003002015344788996178) (lf 11208351879)) (node (lf 101166412513416) (lf 116559507521576) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583965263) (lf 909834889686761540) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 1098959680724140052) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 13087752250) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583703081) (lf 11677925422) (lf 7583703081) (lf 7583703081)) (node (lf 16577650839) (lf 891787497707962376) (lf 16577650839) (lf 16577650839)) (node (lf 141304224653533) (lf 108857020432420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 954842291477250064) (lf 14698111123) (lf 14698111123)) (node (lf 31339772715033) (lf 9298239990318203011150) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095471648) (lf 6936642381429482881036) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 97863514603568) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 15033171992) (lf 2214797329) (lf 2214797329)) (node (lf 1441222253261226016) (lf 105013293416468) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 15906726059) (lf 765693303332306964) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 846777891995222072) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92368641532038) (lf 107214866432024) (lf 92368641532038) (lf 92368641532038)) (node (lf 59926672416811) (lf 1080959575597105196) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020456222074355730) (lf 1098987173548294214) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 93461709930532) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 16912769148) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376418857106) (lf 954863184614424630) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 765686710423339016) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 91264834207782) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 9664659472) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104750433446281258) (lf 107764958093380) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990887) (lf 76971182948364) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 103359462211632) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 756690502258327580) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 111063492804644) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 801722100888240148) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359067) (lf 1062950674377801784) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 882808888037507132) (lf 548869)) (node (lf 56627600613383) (lf 10469343260) (lf 56627600613383) (lf 56627600613383)) (node (lf 127008023109831) (lf 120952655151140) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168868) (lf 909808493555744788) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9597722763) (lf 117660831105048) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 954863182198259756) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 134153237332048) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 93463857414180) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1135020368882270286) (lf 12013723795) (lf 12013723795)) (node (lf 7852204083) (lf 1080963974181027894) (lf 7852204083) (lf 7852204083)) (node (lf 138003407855819) (lf 846751500763267080) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 9002857875967457067046) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 103914654638229) (lf 8855391997673941401616) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 1004384089891045384) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 747674507178983436) (lf 1925283) (lf 1925283)) (node (lf 3424553) (lf 1098981670956531760) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8707755023276515573828) (lf 1597579)) (node (lf 1384489) (lf 119857237147676) (lf 1384489) (lf 1384489)) (node (lf 7047094281) (lf 108864469516336) (lf 7047094281) (lf 7047094281)) (node (lf 62129722695761) (lf 8117396136133673811988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720907) (lf 11275624488) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328842871013457934) (lf 16107044908) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327672045637) (lf 630578717843881992) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 891810587452260388) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558232961156) (lf 138551552344184) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852040213) (lf 14228062292) (lf 7852040213) (lf 7852040213)) (node (lf 68725718556701) (lf 846751503716155400) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 9002812842170206535722) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 819747494782369816) (lf 270359) (lf 270359)) (node (lf 4094124061) (lf 1098953083654496264) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 76971183046668) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 134148203872304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 9003002008747719229510) (lf 10000375941)) (node (lf 57727112224777) (lf 1008898681950535720) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 1062954527366152242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 891794095449096212) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 1080987063388209196) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206549) (lf 8117233999950018412552) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672121417788) (lf 103359462211620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428896601853558792) (lf 7600815242275805528080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 16912449656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1098953083654373384) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 8707755008982864412714) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 954858784151683096) (lf 1826971) (lf 1826971)) (node (lf 138551150198940) (lf 105013292957716) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121032745) (lf 882782498147827724) (lf 8121032745) (lf 8121032745)) (node (lf 3260741) (lf 846774593460338738) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 8265069178910537269288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096337) (lf 107759119622212) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389332) (lf 9003001981259928535060) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072136) (lf 14227767331) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3959873587) (lf 8855419035764380090414) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 74773770305544) (lf 15101255893) (lf 15101255893)) (node (lf 139104664395965) (lf 115454224498724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 1134986279256424464) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 9298140915524447191126) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 666609717644263436) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 891813885987192880) (lf 3522841) (lf 3522841))) (node (node (lf 794657) (lf 1135020364117164056) (lf 794657) (lf 794657)) (node (lf 1614019) (lf 1098959680724262932) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 882786895388770324) (lf 15772246187) (lf 15772246187)) (node (lf 3293521) (lf 882806689014251576) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 8707755018878469062716) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1008892084880769052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 134148203995172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 81370840170516) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 13087211544) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 1135007169977434156) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605092909203) (lf 1098993770618060882) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 101158828245028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 1080981571400237142) (lf 14161436819) (lf 14161436819)) (node (lf 3422855189) (lf 8043744288718243676218) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 990866690986606600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 9002920926362240368678) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 963849493148254224) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001260109995) (lf 105012487651336) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 6936741460621285212172) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 990899676335603760) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1098986069003206724) (lf 1089541)) (node (lf 57727112241189) (lf 138548935098396) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 12818645040) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991999184976) (lf 7231970434992514236436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 79174300680324) (lf 102265520603180) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384971407) (lf 1080977167783411756) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832804051) (lf 9002641686692668473352) (lf 14832804051) (lf 14832804051)) (node (lf 16846250171) (lf 1062947375842476068) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 9663873040) (lf 3691192343) (lf 3691192343)) (node (lf 65424633159703) (lf 131955757547606) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218715) (lf 882780299124572168) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 9002839863767970807850) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 95660598984728) (lf 221199) (lf 221199)) (node (lf 499741) (lf 105012756086796) (lf 499741) (lf 499741)) (node (lf 7047274535) (lf 1098955282677366796) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 1098993765584617520) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 115455700910160) (lf 2617319431)) (node (lf 57728185999369) (lf 95668786282536) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 105015709335608) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 909808493958610964) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 1135014320159031342) (lf 13892968591) (lf 13892968591)) (node (lf 3288703017) (lf 1135039055815114796) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248672278) (lf 747672307484622856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 1098981670956531748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 756683910288834576) (lf 6107144219) (lf 6107144219)) (node (lf 466999) (lf 8265105228598277226574) (lf 466999) (lf 466999)) (node (lf 1843423) (lf 1098953083654569992) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1062942977796407338) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 1080963973643681816) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 882810540257738772) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 990868890010124300) (lf 8255283307) (lf 8255283307)) (node (lf 3457353) (lf 9002920932959310135346) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2751668233) (lf 1008895936393117712) (lf 2751668233) (lf 2751668233)) (node (lf 1053944579064422562) (lf 819750793317302316) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716473473078771728) (lf 1098986069003329604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554908754148) (lf 765703198936973348) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (node (lf 1753300) (lf 6789149491433807593480) (lf 1753300) (lf 1753300)) (node (lf 9445872513900345000124) (lf 115455700910116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 7896044212248988041232) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416630952) (lf 1008926171352268890) (lf 12416630952) (lf 12416630952)) (node (lf 106994141370981130044981282) (lf 765688905285795852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 990893079265738800) (lf 3522845) (lf 3522845))) (node (node (lf 123156108116112) (lf 981902372551442456) (lf 123156108116112) (lf 123156108116112)) (node (lf 11953940565910645915652) (lf 105015306240036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630956) (lf 81370840072212) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277139) (lf 9002902921859335503928) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1062952873400860732) (lf 1335429)) (node (lf 100616656707719) (lf 95667980976156) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047012421) (lf 105014769352746) (lf 7047012421) (lf 7047012421)) (node (lf 16175194287) (lf 6936777493816350752788) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 10940022812) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 1008908577555300396) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 129749620686943) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199416) (lf 5369102372) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 1008926176385433690) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094107669) (lf 123159127523406) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057755) (lf 9002812823478508863496) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 9003074048749571244070) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 1008885489422041104) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150620029082) (lf 882780300131205128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 765688909446594572) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 108857020432432) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1062957271447568452) (lf 2483134469)) (node (lf 31338833174537) (lf 8855419025868775440412) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 860288695843356722) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541484) (lf 846758100785922068) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 119857706909740) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1008922871206674476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 666607514862911496) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926889492573) (lf 891813885987192868) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642899) (lf 79172890460176) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 131956025983066) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 7748524298456525225992) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056865) (lf 8707709972986590625834) (lf 1056865) (lf 1056865))) (node (node (lf 10551960966120767406094) (lf 116553870049304) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8389107741) (lf 891817738975625228) (lf 8389107741) (lf 8389107741)) (node (lf 16577781959) (lf 8117396131735627300876) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 129749620686896) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 134148204068944) (lf 10134560903)) (node (lf 101166412513416) (lf 8264961092519480180776) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 882808887433527356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 990873288056635412) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175837705) (lf 1008913531129298998) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703085) (lf 119858445107246) (lf 7583703085) (lf 7583703085)) (node (lf 14430134423) (lf 828737101985251336) (lf 14430134423) (lf 14430134423)) (node (lf 141304224719085) (lf 1062957271447273508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 837748699420786704) (lf 12550643867) (lf 12550643867)) (node (lf 3825655849) (lf 1008919574282502222) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 666609713886167052) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 846774590507466800) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 14227767320) (lf 2214830097) (lf 2214830097)) (node (lf 1441184869865881632) (lf 105013293219860) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040960235) (lf 1062926485121990668) (lf 16040960235) (lf 16040960235)) (node (lf 3260747) (lf 9003074055346641010738) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79174032212100) (lf 10939105304) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 954858784151683116) (lf 26941055131685) (lf 26941055131685)) (node (lf 102157552558725185994768402) (lf 990900782491205702) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 891803990382395428) (lf 2023543) (lf 2023543))) (node (node (lf 87970662154376) (lf 16107724912) (lf 87970662154376) (lf 87970662154376)) (node (lf 837769598262853778) (lf 8855364996966898057270) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 7231889363602151653384) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 134148204068900) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 119856431841296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515688) (lf 9298240000213807661152) (lf 1515688) (lf 1515688)) (node (lf 1876163) (lf 846753699786424332) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 882808885621522480) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 123153356161048) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 107758515421220) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314358828) (lf 765693303735009300) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424599) (lf 1098979471933440056) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1098981670956892220) (lf 1335431)) (node (lf 8486322024707362447522) (lf 102265050841116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047012361) (lf 1098983323848310826) (lf 7047012361) (lf 7047012361)) (node (lf 16040911023) (lf 801722104512135188) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 107212853674012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 14227767340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132995624981) (lf 1099008059235991647) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 134148203610148) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 123158389522528) (lf 117108525670533) (lf 117108525670533)) (node (lf 7852204053) (lf 117661971955796) (lf 7852204053) (lf 7852204053)) (node (lf 68725718605853) (lf 9002839845076273135624) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 93463857463338) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615939724) (lf 10469212184) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499771) (lf 74773770788872) (lf 499771) (lf 499771)) (node (lf 7852564517) (lf 828739301008605196) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 115454224498736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 1062958370958999622) (lf 4630814725)) (node (lf 26940786647049) (lf 837761893560320040) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 891817741525762098) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181843694) (lf 7748515297854340235284) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731956875) (lf 138549404860460) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 981902372551442476) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416773) (lf 7305577260705321746440) (lf 16443416773) (lf 16443416773)) (node (lf 68726792364093) (lf 1098979471933243428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 963870385950048390) (lf 756683905188560912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 15033368672) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053717661) (lf 9002920909869565952008) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304157569248) (lf 882798992432857130) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1564833) (lf 131948911886360) (lf 1564833) (lf 1564833)) (node (lf 68723570745373) (lf 1098983321835044876) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584161895) (lf 846753701128798220) (lf 7584161895) (lf 7584161895)) (node (lf 3522881) (lf 828760193340211250) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 1098999263142936668) (lf 13355835527)) (node (lf 12349415560) (lf 117659019165736) (lf 12349415560) (lf 12349415560)) (node (lf 5436465169) (lf 945863686705791044) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 8117513229723985657876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 1008908582051905594) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 138550143057966) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116164807) (lf 909801896485879816) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653501) (lf 108858631045156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 963849490866208784) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 1135020364117508174) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 7305577262904345001996) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490065) (lf 1062947375842476080) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 16107044888) (lf 270361) (lf 270361)) (node (lf 565315) (lf 81370840555540) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 81367081975828) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 8707709980683172020280) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92368641532036) (lf 1335320) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538124898341) (lf 95665565057068) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 1098987168514957382) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 828755793682972708) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8855401025763917086774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 8707628889501600137224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 91266444820518) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 138548129792016) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104750433446281242) (lf 115461539487826) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892547) (lf 990868890009763852) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 945859281344233520) (lf 3326245) (lf 3326245))) (node (node (lf 3020234789) (lf 92369446043676) (lf 3020234789) (lf 3020234789)) (node (lf 5839118407) (lf 12818448420) (lf 5839118407) (lf 5839118407)) (node (lf 1135039063399416036) (lf 828743699055116308) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490139) (lf 1098979471933636664) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 8707746011679214305340) (lf 90119)) (node (lf 88858040197222780681601030) (lf 927827290380140572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151111) (lf 12818645028) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 81369229557780) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 119859854393368) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 1008906378532012076) (lf 59926403964941) (lf 59926403964941)) (node (lf 133604958691475) (lf 990907373118521426) (lf 133604958691475) (lf 133604958691475)) (node (lf 1112522164304265398) (lf 93465468026916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 116561319755860) (lf 14161207443) (lf 14161207443)) (node (lf 4094058533) (lf 123157785346106) (lf 4094058533) (lf 4094058533)) (node (lf 120410684874907) (lf 882780298319101960) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 882796791798988838) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 9298113855443775946768) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393259) (lf 105012487553032) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 9002758782482003574796) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 891820483057057840) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3408241) (lf 9002902928456405270596) (lf 1335443)) (node (lf 26940786663461) (lf 123155772080156) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477237857751449608) (lf 12818448432) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 62129722695729) (lf 828743702276407316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321394720901) (lf 1080956280485314600) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328842871013425166) (lf 983084) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995510293) (lf 6936606350433440595976) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 97861903990820) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 702640708586242064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716799950966112276) (lf 138552693194836) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12839492374438441861204) (lf 8707709954294892953608) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067553) (lf 6936804527508742930474) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 11274616856) (lf 270351) (lf 270351)) (node (lf 8389107771) (lf 860268902083624972) (lf 8389107771) (lf 8389107771)) (node (lf 134156258156740) (lf 990868890009862156) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506487) (lf 990907372917112880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 1062958370959196230) (lf 13221601413)) (node (lf 31339370061833) (lf 1080956277062205480) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 1098983324385181746) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 7748524305053594992660) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 963877534318641198) (lf 13892706443) (lf 13892706443)) (node (lf 3288719377) (lf 123153356161068) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 666607518621007880) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792886373586534460) (lf 990895278289027108) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598984) (lf 7895963147455695224848) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361651826838) (lf 8043735292514105196622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 945830695518486536) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 9002902914162754109482) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 12214255640) (lf 1237135) (lf 1237135)) (node (lf 138551150198940) (lf 860285395295158292) (lf 138551150198940) (lf 138551150198940)) (node (lf 108807751488355205487820840) (lf 8707745985290935238668) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293509) (lf 9002857882564526833714) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 8855364989270316662824) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223377) (lf 1062957277017636932) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 1062930883168501780) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 14228676692) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 8855446057362144362542) (lf 7717969971) (lf 7717969971)) (node (lf 15034138836) (lf 1062924286098178056) (lf 15034138836) (lf 15034138836)) (node (lf 139104127525053) (lf 6979977252) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825541145) (lf 8855446079352376918102) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 8707529812508821061644) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 909828284765110320) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 981901273039798296) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 105014500835364) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 891794094777729044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162451) (lf 891813886658396216) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 9002902924058358759484) (lf 1106053)) (node (lf 100617059377319) (lf 1080949679992438812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 860285396503117862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 1062930883168043028) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 138551552344088) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350157) (lf 12482723884) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206034056162730178) (lf 1098993765584724050) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515448) (lf 103358119936036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 117660831383638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852154917) (lf 116562057658446) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029609626) (lf 74773770403848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 91266445082662) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 9298122862643030704144) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001260109979) (lf 860285394489851912) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 7231889365801174908940) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 107759119401008) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3506545) (lf 8117513256112264724548) (lf 872488965)) (node (lf 31339370061863) (lf 8855364982673246896156) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519691862294538) (lf 6980100144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991999184944) (lf 7305757411287486660628) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 85771571798154) (lf 1335340) (lf 85771571798154) (lf 85771571798154)) (node (lf 855780147877691534) (lf 113257751363628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916741) (lf 666607514057605128) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 1098976173398310948) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 963849490866044944) (lf 5838675991) (lf 5838675991)) (node (lf 11437512781245968695318) (lf 14362280022) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890977949) (lf 882780300735184904) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056889) (lf 7231970447087142141994) (lf 1056889) (lf 1056889))) (node (node (lf 778267) (lf 100059182366744) (lf 778267) (lf 778267)) (node (lf 1024061) (lf 860285394758287372) (lf 1024061) (lf 1024061)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663)) (node (lf 3473723) (lf 120953259130928) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1062964968028782672) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 8855220874082240544808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1071978770998051014) (lf 1062954527768805432) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 7748542319452104507412) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941055115281) (lf 138546787581996) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248573974) (lf 765686706262540296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 891820483057057828) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107389979) (lf 9297915697060171284496) (lf 6107389979) (lf 6107389979)) (node (lf 3825655849) (lf 9298122896727891165262) (lf 3825655849) (lf 3825655849)) (node (lf 1827035) (lf 9003074032256896827400) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 1098971775352242218) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627507527822) (lf 100063611633688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 882786897200971796) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 76972793921548) (lf 7315742795) (lf 7315742795)) (node (lf 3539273) (lf 1098976173398556722) (lf 3539273) (lf 3539273)))) (node (node (node (lf 79790579942186610048679940) (lf 1008913528579162128) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981793255562) (lf 837765192095219756) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 909835989198389318) (lf 1728595) (lf 1728595)) (node (lf 138554908754132) (lf 91262686642212) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 79724123619464) (lf 15033720928) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213631667) (lf 8855274924974350483510) (lf 133603213631667) (lf 133603213631667)) (node (lf 1835222) (lf 747672311913824264) (lf 1835222) (lf 1835222)) (node (lf 9445872513899808129212) (lf 1062970465587003428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85835946946058649289785356) (lf 113259361976336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416630952) (lf 1080983765390327898) (lf 12416630952) (lf 12416630952)) (node (lf 1892581) (lf 76969035464716) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 101162049536048) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 1008926169741606936) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 105015708942372) (lf 125908377182341) (lf 125908377182341)) (node (lf 13429734148749317144620) (lf 1098959680723779604) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293523) (lf 9002920936257845018680) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1098981670956695612) (lf 1597573)) (node (lf 127005875314855) (lf 8855220867485170778140) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294601) (lf 860285396771553322) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 7231925398996240449556) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1080966172666970156) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 134153237332072) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 120952453464100) (lf 2056315) (lf 2056315))) (node (node (lf 5704458261) (lf 119859854639194) (lf 5704458261) (lf 5704458261)) (node (lf 7852236857) (lf 131955220676686) (lf 7852236857) (lf 7852236857)) (node (lf 53332555816989) (lf 7231952413996934955016) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 828755793683021866) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 1080943083460100112) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150619963546) (lf 891817738707189768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 8707628891700623392780) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 108858631045168) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 1098986069003403332) (lf 4630618117)) (node (lf 57728185999399) (lf 8855446047466539712540) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 860290894866645042) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541484) (lf 8707709960891962720276) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 119859854393388) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1080980466318344236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832804037) (lf 6567707497755597504520) (lf 14832804037) (lf 14832804037)) (node (lf 68727329366109) (lf 101160438923300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 702640709660016656) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669491) (lf 14630715482) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218709) (lf 891787499989942280) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050865) (lf 9002857878166480322602) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 117653515894808) (lf 1319067) (lf 1319067)) (node (lf 4094009373) (lf 891789698409218060) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 8707691942095406694412) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 134148204068912) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 1099008059235991632) (lf 11208302727)) (node (lf 12349415590) (lf 819747499211669544) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092016033906830) (lf 891820491177246788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 81370840432660) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 1135014320695902262) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695672337) (lf 123156980039726) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650887) (lf 846751500763168776) (lf 16577650887) (lf 16577650887)) (node (lf 141304224719069) (lf 1098986069003108388) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 9664036880) (lf 14698127515) (lf 14698127515)) (node (lf 3825655833) (lf 9298167932724164952142) (lf 3825655833) (lf 3825655833)) (node (lf 70925010313297) (lf 6567707499954620760076) (lf 70925010313297) (lf 70925010313297)) (node (lf 3375377) (lf 882803388063301680) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 14362001432) (lf 270365) (lf 270365)) (node (lf 1441222253529727008) (lf 945837291984273428) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16846266603) (lf 1098955282677825548) (lf 16846266603) (lf 16846266603)) (node (lf 3293515) (lf 846777890384609336) (lf 3293515) (lf 3293515)))) (node (node (node (lf 756683911430455428) (lf 107214061027352) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350187) (lf 963865983540641836) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438002440724053245970) (lf 108864469794886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 91266444738596) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1335416) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322978) (lf 8265096208204882935862) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278171) (lf 7305676339897124077576) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056879) (lf 1099008059235991588) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 123154966773776) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1135039055815180400) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 882782497342259212) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 891816085010481200) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 131949449314328) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 108864469516324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091627) (lf 765693307493105684) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490135) (lf 8707854095871248138296) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 9003074060844199149628) (lf 1597575)) (node (lf 8486285992611741450374) (lf 8855274910680699322396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094341) (lf 105015306240048) (lf 7047094341) (lf 7047094341)) (node (lf 16040714415) (lf 9002812830075578630164) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 1135014318951071772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90673421238059478307651596) (lf 14362001452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327135158341) (lf 5460866824533992112136) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 828760191729549348) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 1135030262339436640) (lf 85771907383428) (lf 85771907383428)) (node (lf 4093943829) (lf 119860995244116) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057749) (lf 7231970428395444469768) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 93465468076074) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414155484147122316) (lf 1008892084880637976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094124077) (lf 1062954524547579912) (lf 4094124077) (lf 4094124077)) (node (lf 6778560549) (lf 846753699786522636) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 120952453726256) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 1098987168514834502) (lf 9463472261)) (node (lf 57727649128485) (lf 11274649640) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 909832140035276850) (lf 1695823) (lf 1695823)) (node (lf 17181843692) (lf 8117450179329202356244) (lf 17181843692) (lf 17181843692))) (node (node (lf 9731956871) (lf 138551552344108) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688749) (lf 1008923970718318636) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295802005) (lf 7453151213295266594824) (lf 14295802005) (lf 14295802005)) (node (lf 114852675792889672658419804) (lf 882808885621522468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84626873552489231146975240) (lf 6420223621556246741008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197329564) (lf 945830694042075144) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 8707746001783609655338) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 8053424152) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 105013292859412) (lf 139100906021021) (lf 139100906021021)) (node (lf 8121098345) (lf 846753702739410956) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 9002839868166017318962) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 756694357259911184) (lf 9003074078436385194076) (lf 11208417415)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 945863680263340100) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 9002956945263654748180) (lf 8389599349) (lf 8389599349))) (node (node (lf 82208726765350394861289480) (lf 1008913531397734458) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 7822347324439237607470) (lf 7583703057) (lf 7583703057)) (node (lf 118211661586583) (lf 74772159692808) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224522429) (lf 1062958370958917668) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 1008885487811002384) (lf 14698111115) (lf 14698111115)) (node (lf 466985) (lf 8855401042256591503444) (lf 466985) (lf 466985)) (node (lf 17248821469) (lf 7453151215494289850380) (lf 17248821469) (lf 17248821469)) (node (lf 3375385) (lf 1098976173398310960) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 983064) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 1062954525352886292) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 801722100888141844) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 9002857885863061717048) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2885787659) (lf 1597464) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 1135002771930857516) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092925651) (lf 111057654505546) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 846770192460890148) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 1008919577168183374) (lf 10403094675) (lf 10403094675)) (node (lf 4094107699) (lf 8855419040162426601526) (lf 4094107699) (lf 4094107699)) (node (lf 121510733439179) (lf 9002776794681489833992) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 6936777503711955402790) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 8855364976076177129488) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104750433446215706) (lf 12818645087) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892515) (lf 76972793561100) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 990895278289027120) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 783712100156801052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912925767) (lf 115461539381284) (lf 6912925767) (lf 6912925767)) (node (lf 131957302051044) (lf 846758097833033748) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195229) (lf 9003074058645175894072) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 891816085681651772) (lf 155655)) (node (lf 88859811120685952419553314) (lf 954848888547016732) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575865442498) (lf 129749620613156) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 945837291111579668) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 123158389325848) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 1080963973643681836) (lf 33538393350181) (lf 33538393350181)) (node (lf 133605361377491) (lf 115461539561554) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 1062942977795899428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 4094058517) (lf 138550948364346) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675210) (lf 891787497708060680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 891803991053746214) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 8043744265628499492880) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 74773166325768) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 765688905688498188) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 107757508788272) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3441009) (lf 107759119499332) (lf 1597587)) (node (lf 31338833174565) (lf 131951865233436) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 6375997488) (lf 1663051) (lf 1663051)) (node (lf 62129722499121) (lf 8707691946493453205524) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702640716170477700) (lf 100066497314860) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 16912449580) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 7748263089678137262088) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 990889780730806308) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558702747780) (lf 756683904919994384) (lf 116558702747780) (lf 116558702747780)) (node (lf 11363716799950965997588) (lf 119861129461846) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12839366271999406669852) (lf 9002857859474782650376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056893) (lf 828755795293700138) (lf 1056893) (lf 1056893))) (node (node (lf 778273) (lf 1080956277062172696) (lf 778273) (lf 778273)) (node (lf 68723570860061) (lf 1004384090159480844) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 76972793659404) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 115455700910128) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 1098987168515031110) (lf 13221666949)) (node (lf 57728186064937) (lf 92367030157352) (lf 57728186064937) (lf 57728186064937)) (node (lf 113813078204559) (lf 860290895269298232) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 8117459186528457113620) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 981891932828155950) (lf 11745222791) (lf 11745222791)) (node (lf 7583703087) (lf 1135030259721961516) (lf 7583703087) (lf 7583703087)) (node (lf 9003002017000365523092) (lf 8707529810309797806088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245805) (lf 103361072824356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345582600) (lf 8264898028930557345808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653868811560468630) (lf 8265096221399022469198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 9003001974662858768392) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 93465468338218) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 981884780365135896) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 860288693830090772) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 891789697402585100) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 9002893911361545863218) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677860873) (lf 13087408144) (lf 1677860873) (lf 1677860873)) (node (lf 129205167055019) (lf 8855446054063609479208) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 1062957271447494724) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461525) (lf 1098959680724336660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 14362894422) (lf 88520417976457) (lf 88520417976457)) (node (lf 7718002739) (lf 1008901982096457774) (lf 7718002739) (lf 7718002739)) (node (lf 15034138836) (lf 1098953083654012936) (lf 15034138836) (lf 15034138836)) (node (lf 9445872513900345131228) (lf 129749620490276) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 8855220860888101011472) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639529) (lf 1080981566367072342) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 9002677717688710758412) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 101160438923312) (lf 3391773) (lf 3391773))) (node (node (lf 15100813469) (lf 1008922871206674456) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 105014769303588) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 81369229459476) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 891813888269008952) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 990895278289190972) (lf 1138821)) (node (lf 96218610196615) (lf 85769960390684) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 860288695038050342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1098959680723877908) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 89620667007004) (lf 11476885643) (lf 11476885643)) (node (lf 59927477755949) (lf 954865381221548076) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929188018558074372242) (lf 120959097700444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 107756703318052) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 1135024766928781398) (lf 1220629) (lf 1220629)) (node (lf 7852154901) (lf 117661569302606) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956382669815962) (lf 1062924286098276360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 1062940778772955174) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 8265123208911926280208) (lf 121506572181645) (lf 121506572181645)) (node (lf 7010609527555859234970) (lf 860288693024784392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 7305676342096147333132) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 1062957271447273520) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 9002956971651933814852) (lf 2483101701)) (node (lf 26940786663433) (lf 8855392004271011168284) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 134153237332016) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 846758099175309332) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85771370446980) (lf 1597484) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 1135020364117164076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416787) (lf 6124985639985762959368) (lf 16443416787) (lf 16443416787)) (node (lf 9298289549712696230074) (lf 846777889042399268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 1008885487810838544) (lf 5838921751) (lf 5838921751)) (node (lf 11437512781245968597014) (lf 138552827412566) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103053766869) (lf 8707745983091911983112) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657969249) (lf 846770193803214890) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 360472) (lf 188431) (lf 188431)) (node (lf 4094009373) (lf 882810539720867852) (lf 4094009373) (lf 4094009373)) (node (lf 16040911047) (lf 6936804511016068513804) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1062970465587003440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1098993765584617552) (lf 4765048839)) (node (lf 89464347826477860678565896) (lf 783718702192640040) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 999912930287337614) (lf 1098983324787834936) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 9002920916466635718676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 113261375242286) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134471) (lf 74770012209160) (lf 14430134471) (lf 14430134471)) (node (lf 139105067180221) (lf 107757508788260) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 783705503087034384) (lf 10537361555) (lf 10537361555)) (node (lf 3825655833) (lf 8265123242996786741326) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 666609713080860684) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 9003074050948594499626) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 12482723864) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 891817739512496148) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1062926485121794060) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 9003001997752602951730) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92918464454791) (lf 1080953530431176720) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 11677319212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 945864786217418822) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416615636) (lf 828753594659684388) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87970662170764) (lf 15033983072) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945163411) (lf 131953610063926) (lf 133602945163411) (lf 133602945163411)) (node (lf 1835220) (lf 9002758780282980319240) (lf 1835220) (lf 1835220)) (node (lf 9335178535360133824700) (lf 1098999263142838308) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127537679366701088780) (lf 116557896908816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515702) (lf 9298239996915272777818) (lf 1515702) (lf 1515702)) (node (lf 1925349) (lf 801717702841630732) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1062950674377408560) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1080983764853276696) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 105015977410596) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788193594314407980) (lf 747678908983590932) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342675) (lf 101162049732664) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 9003002003250161090620) (lf 1138823)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047094343) (lf 860288695306485802) (lf 7047094343) (lf 7047094343)) (node (lf 16040943791) (lf 7305712375291212873748) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 102262634922028) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 134148204068959) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 6979715108) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704491029) (lf 1080987068958376032) (lf 5704491029) (lf 5704491029)) (node (lf 3825508373) (lf 13825409102) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605909) (lf 828737103596027912) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 846770192460939306) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 9298239956233342550032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 891787499385962504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 9002776796880513089548) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 1098987168514752560) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 945864778902536262) (lf 2483200005)) (node (lf 57727112241161) (lf 783718697226567720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 882810542271004722) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175186156) (lf 9002857866071852417044) (lf 16175186156) (lf 16175186156))) (node (node (lf 5301739535) (lf 123156241842220) (lf 5301739535) (lf 5301739535)) (node (lf 26941189365801) (lf 116556286296108) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 6789068426640514777096) (lf 16443482325) (lf 16443482325)) (node (lf 68727329366077) (lf 101162049536036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 85771570872336) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 138553095848026) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890928797) (lf 8707754990291166740488) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050849) (lf 7305793452179133595690) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 119852807585816) (lf 1319063) (lf 1319063)) (node (lf 8389107757) (lf 945832893937762316) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 9002839847275296391180) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 1099008059235991600) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 990907373722501202) (lf 13355786375)) (node (lf 11342758024) (lf 113260972589096) (lf 11342758024) (lf 11342758024)) (node (lf 6510223439) (lf 891820484734795844) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 1062930883168305172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44532435656717) (lf 12483584058) (lf 44532435656717) (lf 44532435656717)) (node (lf 3288670225) (lf 131953073193006) (lf 3288670225) (lf 3288670225)) (node (lf 14430036119) (lf 882780298319003656) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719037) (lf 909835981346619428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 927820693310373904) (lf 12550627475) (lf 12550627475)) (node (lf 8120639543) (lf 1080977168320561230) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 6789068428839538032652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440913) (lf 97861903990832) (lf 3440913) (lf 3440913))) (node (node (lf 6509830173) (lf 14630469656) (lf 6509830173) (lf 6509830173)) (node (lf 1441222253529661472) (lf 990873288258060308) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15906726091) (lf 9003074034455920082956) (lf 15906726091) (lf 15906726091)) (node (lf 3342667) (lf 8117414170323392626744) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92368171745412) (lf 107214597963800) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055131661) (lf 1008901980485435436) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438020455122562727954) (lf 108858631249990) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 1062940778772611108) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 1597560) (lf 5570207763) (lf 5570207763)) (node (lf 1089971177395601554) (lf 8855392018564662329398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398212635) (lf 765686708812726280) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 828753594659766310) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 131951059927056) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064487979) (lf 105012756471820) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 891789696731217932) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 909830483788398640) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 1135039055815114776) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 108858027065380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091621) (lf 9002776801278559600660) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539287) (lf 9003002001051137835064) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 891820483728162884) (lf 1204363)) (node (lf 8486322021408760414342) (lf 113260167282716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383241) (lf 107764957872176) (lf 5436383241) (lf 5436383241)) (node (lf 8855513644349823500462) (lf 6936804515414115024916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652990688889487364) (lf 92369915838504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 14630469676) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 630578717038575624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 846774590507466788) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 1135030264486920288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7852236837) (lf 123159530176596) (lf 7852236837) (lf 7852236837)) (node (lf 53332555767837) (lf 7305757404690416893960) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 1062942977795948586) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 1080949679992307736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124061) (lf 1062924286098661384) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 882782497342357516) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 6979977264) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 8117513257211776352326) (lf 10000343173)) (node (lf 31338833158153) (lf 927833887449907240) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523139655) (lf 990896933328093234) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 9002893894868871446548) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 878301994572759086) (lf 11745239183) (lf 11745239183)) (node (lf 3288719401) (lf 1080981565829988396) (lf 3288719401) (lf 3288719401)) (node (lf 16443416725) (lf 666607517010395144) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658419772) (lf 891816085010481188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330320810210796666888) (lf 6715371526736136437776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135801968320663) (lf 16107110512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135028616763703452) (lf 74773770665992) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195139) (lf 891806190077001770) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 138546786959384) (lf 1269903) (lf 1269903)) (node (lf 12685099164) (lf 860278798225293332) (lf 12685099164) (lf 12685099164)) (node (lf 66528037642281) (lf 8707709956493916209164) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 846774591849726002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 89619861700624) (lf 1099008059235991656) (lf 13355901063)) (node (lf 32438747504683) (lf 131952670539816) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412305) (lf 990899676537126980) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 990873288862040084) (lf 8121131093) (lf 8121131093))) (node (node (lf 82209907356971112272592904) (lf 13825761358) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 91882494582086001678942224) (lf 8043735274921919152174) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 945830694041714696) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527069) (lf 1098987168514752548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 1080943082922672144) (lf 14698373275) (lf 14698373275)) (node (lf 466969) (lf 981901275053113428) (lf 466969) (lf 466969)) (node (lf 15101304993) (lf 666609716033650700) (lf 15101304993) (lf 15101304993)) (node (lf 3424537) (lf 846777889042399280) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 16912449560) (lf 270353) (lf 270353)) (node (lf 614467) (lf 1062930883168428052) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 828743699055018004) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 7305793459875714990136) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033271307) (lf 113262784528408) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964965) (lf 12214255660) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211795902611) (lf 1098989372571549770) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 882798990016725028) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 3825623077) (lf 8855446061760190873654) (lf 3825623077) (lf 3825623077)) (node (lf 121510733373595) (lf 801715503818473480) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 9002812839971183280166) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 7896161305839299887120) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648939) (lf 630578720997998600) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1062926485121433612) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 103361072824368) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 5839052807) (lf 115455096930340) (lf 5839052807) (lf 5839052807)) (node (lf 138554573168874) (lf 882786895388868628) (lf 138554573168874) (lf 138554573168874)) (node (lf 3244381) (lf 7305793462074738245692) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p28590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaba15ac3cf056911562a8845484d307dc134426d83ee09b2135c1f704d5141e2a6850687e30f8c1f843ef87c60fba21dc3e7087510d61f3843488670f9c219509383f2424a227c551089d11362a8844c88a715442294341879a0d021a2c3cd06890d1e1e68346891b0fa4246439787960e5a1c8c3cb07210e3e1e5838e843f07d410f421b83ea086a110c1f5044109be0fb826e85e707e417942f783f20bda249c3e9092508660fa8218881b0f9420644e18a9e13821a1c3cd06850bee0fc82fa85eb07e417a42f983f20be2138c1f704e1103e1f2840e88170f94205440787ca101a204c3e5081110de1f3843688730f9c21c449187d21242287c54d0a1d142e2a6850a8a131534284450d8a9a1432840c3e7210115862a58560a22b07dc88a50d183f2434285bc3cd216d131602384c4a2cf184c31d516581e2016410e516382824586404875f90721d7a8afc1010249457625f866c8f0720e43c147f5901e1fd23d1c8390f45456e02c81cca2b3054c0ca5157897201ea1fbc5a107ed45562fa85f70b11454e0ae8120a2a3031c0618028a29f150c3998556a29b38247be81651b49452e35085330dd5123e1f4848ea2930ebc28f912ea28f0f3c05f85f2a28b1284816514382ba02ec0e651418e56147c89c81d7102205c43b5c7bd0ed544be0f1912e89f7053434d846f09f544fe35183908ab7150c2ad43f580820fd289ec60f0c1a162289dc809106f20e441b51398a86075c28f8556a26f0d9c4d1c36906ae268a89ace632062127c82c49cd8e0e1c34373448f8caa123a4d4c9cd135144ce7c88e0f093e3eaa247c10b091d44c639a90d322521622897c5430e66155c86c83d694ab0f9c2f1858887270f2c1c9478b8f5e1e2a4e6c36506aa29524d4c9cd06a626a2896c2fb005209940ad8394a257015410f51298b6a16c438e5127851e0a646b651258d460e4a869c73521a5448e1f4848e8e97200c3a55121807e01da88fc345026a01da88ec0b50549446e2b5820b0e9220621cac3cb072944661e586a30729445e0a9819aa22b178c049826ea2271c8432e86c085670f3c1595111a22236546c582791b7d365683282751b2944466c38d9d050636a2887c2af221b186c30b8588a21707c403e8262a2132ccc5a085131671441e0f8808104c544162ca83ea8f8b200c3e251038b3e1b8433551018dc612dc33650978b6e425a87fc11702e111462a580c108a120964238849104943f605f80eea1f71c9c1ea50f98f0a1dc277cc1e91df143de040826081e72a842f48b3c81db03cc0dc80eca1eb030407550f38216124a878c331212d0bbe014813105de0d0a877c15502a210d2876c54f0c0600a40a781cca1d71ec43c9c8510f2543a6403876790921d9a873c69f0d3a1622872ca030a2a2a7a77cc0bf01e102c67498ef904523422056c0ad001e02c210ec1f50439438e0448436a12f07d484b50e18356038240dc5510196206a86fc0890871437635284810a15436e2a181e321ae156486cc7b9101b203c40650d783c60f6286ac04301fa00a2869c60d0e390fce02383f2a1a3195408582f6833f1914337419d833a06d40cf50cf8c2618e2866c6a30e39432e0c980aea1931cd437350c7903e1dd2862c7f110a21d72861c5730ade10e2860c6b50be100b601680d5013d42fe11e827303f942f62b9856d081542ee0538175030207323e0c7c1103f20cc40f50b9830e039c05350b78d0604e41a150b583fa17042f650b38b3200e425483eaa16304b433a90af828a42b634890ab8ec2203c41e50a9897e01ea852c6110c7142160dc81b705661c4c1a245f38c260aca093c12b0cee0cbc34887a110a220d2090c6a10a1501ee0938011024101e603d800d00f117be1f390848ac717cc2b185ee8c7b03f408e46378c6e1c2431e50858bc6024c21b46ab8d560e4207ec0fd01f6073240dc61d08a10ac61e782b08de3154430e84548ddf1bbc38286f08fd707e484240038006000485247818aa211423a4c7490f011f3e42087ce898b0f8c262478590821e123a1c7430fd51d063a0881aa14f0f8c25e83f0a14b173421547d58fa220cc3f4477f90861dfa262c5a3098a0fd2156c3cf05591d1e3a387d4a1470f8c1fa477d90821df2850c3e307e51e1e4198786a13f202c3acc82b0eb142760f280a5032d180e0998137005117fe301856f0bfd04c609a81310051426e35081550a15426605a82c501c5425e030821ea12b1ea44288844a12703fc17b467180de01c4014466d8ce215c4336509186c20d2c1af89cca11f42346c382971e3d4236145828904e63652845cd6d1d320a1473c50899dea3a6c1488d80a10f0a5c1458daa9ff318a43138ff8a10b03fc32582f6a10706dc0de819aa10305440aa8438a0ff06e40df819aa0f30cc41b741fd83da07f2839c1f50af20bb41104fbd9f7a41cc83c8ecb05fe3f127decfbd062a0bf41888eaca0eb41d418a83111d3541f6475846f11cd41ee385870502a60e4a83cc30306323a7a83bce8d061a3d4a839d0731f7b3ef4184831f1d393ef675d83051f7941d6745831f1ee141ce7578fb9061a3f72838d0710c4e188c7bf50719f0218a480c506da0da41be2318459162541b659c846512ed41ae1af8361111541a602c805d0399419e02283f6a0cb0a6414782831b0d418e141828f052a39e2830c1e307a9) (ReplayFast.packedGroup 6 0x7740a252698cea1a3292dc12b24b5042608481050399499e23d84eca4cb010403b526385223bb2930c19b222e0544137525f807e047a92ec00f002e01da92dc72b237307748dc5259801a005c057525783b60eb4393835f07a949561e581530399494e0a98394a4a31c1431d51e580ce479a839d07323c947e6136861523f1493e30e80cb08a5493613e8be8a4973a346ce827d1e2d46661ce825f233149260c180fca48f0df41eb87ab0f65491604392438bb209b2920c26d0116021c07751e3877a478a8bbc1e322ed1bd612f839d053a1e343c887930f6e0a8c37a83d6a47f118c59f523d82a6449291dc64b0cdd48e60a5851921fd43860e9875b0ed2438291bc03d014d48a6914815905e548d62cf866aa467012c10552198c3a4862918c2ad038a0d1a917c067028948a6868922905e948b62f0826e8d871a5c361462f859218ba3d2c7610f4948ae1868d10a453194c2855227807e01ca912c2ad04ca04c2911d0f700e548861759150829f053c08c8196a43f03fc17951278aae449c36044938926131a90ed1510565486e1f483e70a11486606582b2a42f206c88a9130a42b006408e51bda37a1f6a860c12f0cf24302909c50d109b06fc3c0417382921a6442681728ed71dac3605211837e1432907c20d055e0ab4389920aa41b0834159920b838a0d121a6c201069a3bda898c0cb226148260058788a40f01940ff8258a38b079c8e251af8e4e46bc1ec5205808a0fda901c0fd0245480601f90f7005147fe0df80f0a3fb01041f851fb8ebe1ed41ec51f98bc61e022acc1e30ab147de07f8122a3eb1da43dc51f39f420a5474951918e6e464210bc21705d600a28f8c14f02a219c28f7c0a323db029487651c78292471a8f5c14f02a200a28f4c1570399471e1d391c6a3cf04ac0a251e5867a0bda8f1c153223147860a78119033145862ad9161028d477e383870d0dd947762f891db8ea620828ecc1010962048a8ebc25f1e2d475633d871c8883182c220464f8c9e1c728e9c60b0545474602b8072a39f178413851cd82920e7c0b951cb87661c9c1eb51c98e1e0e528e3c69906f9471639c8560a38717641354d91851236428e0c1e30e66156a8dfc8310f6546f63f984cca377078403391b98ab645840a251b7808a0fc28b6c73122d946d615682b30c2e09ba8d9c77b0f8d46c61ea91afa2d605128d6c0b9088546ae356850ea35335e46c882731b45469e2b882f6a34b0b1405a91a0a347010c05451a187ae45ec070516da30645b4317484d8d861dae3b5884ca33f07a48cec0c101e1466e14b8d90a333053434d837ca32f04a40e6519580aa0872870d0e102e5464e2d083eea323079c29c8560a31f0554286518d80d2038a8c5c5b7081946260df80eaa30f057c356850ca30b044c0b8518383aa45f28c0d17722ff1ee4406855aa2fb1cc41eb517b8eb61ee28bcc0bf056145de39983d6a2eb059c70550e9a1d205ca8b9c0bf226d156639983d721b215628b8c089015d45be350850ca2db1eec417516b8ec21ee2212c3fb0849450e30090cea26f184c15851318c3a0ac2152c60b054944b63a187c2a24f20c4403511f846e3a5a887c7b9101a453a882c78b0edd43de02880530399434e005876ca18306cc40b50bf8c22114a85dc6110c7542e624e8dfea13332b42508ce6a10b184c1574d958f520dea4d4c10b0caa0be242bc00d00320492362c8310d8921560fa913090a707e48964851808642ea177c3cd05dd213e1e6911e90930f3c8874847851a36522c9c5932181049e1ad8126908715348a144fb8a8a13ea34fc69f21a5210614a9126907344dc4d4483387b64412415c5d121ed203e0dd9084900700f485c47fb8b2242fa131c1f104c509860f882608f7b077c84c45598a861562105c1ef0415081e0f78206841307bc104420583de0812215c3df08550fae1ed83ea88eb0f8423a447187c211c223cc3e108f111ce1f084728883152422047bb8f7a1eea3d3c7bd0f4d1d8e3de87628367203c0d94769901e1da23eec80f0fb91ebe40787fa8eb7203c3ad4761901e1d823bdc7af0ef51d4e3d787528017200c00547e390061f8a3a8c8030ea11fb640187ec905320ac41447cb90561f2a3cbc82b0f2d1e4641587908f3f20e43cf47f390721fca3e4c8390f9120c642488468f5721243d5479d90921e723c7c8490f1d205642888148e8b21443a247f990a21fe23f8c8510fe11f6642887d88f5321443d447a190a21e82411c8231061200641188008fff20cc3ff47d190661f423a7c8330e9d1f7e42187de8f37210c3cd48139082204a39ec8410e791f9642087e48e07215c381481990a61c0a40bc8550e05205642787028ad720542b54813902615aa3b7c8190ad51db640b856a83671dbc0d947458eda06ca005c74500151cfe39f800a8e7b1cf400544cb8a8e132a266c5470999110e2a4844288530f7c214442d87be10b223bc3e108ed155e2a1855687ef0f8c1fb51538a9a454a8a7c1e3229d44fe1e5913e87eb0f8c1fa41218a9a0482895c1f52255419e1f1906694ab07dc52a512587964492878c5b721e1435e39990d6a20f174488350ef87ce43ba879c65521e5437e1f390dea1670f6c85950e387ce438a1f9c3e307e543762a690dc8be70f3c2f95169808a4282355c3cb0d55426e299909aa14f011c85342af879e)) (q (ReplayFast.packedGroup 6 0x190c23b4ba98bd60f6c5d48c3506162f225d4c5eb07b62ea25ddc5d70c012ea6182831d17892e462e785f096131cb434683d915bf1eec41f471b8e5a0f622f5c3db17222fac5d485eb177a0f2c17e92af17dd17ae1808bea87b70f6c5d492b507960f341e782f3243e0bd400f857f0c9609c45f385eb07822ff45f88bbd093e1c441e5871b0e160f3c1df81932136300426386e725822fe42798b0915be097c55845eb98122ef41908bee87b70b841ed859d0b3617aa1edcbbb07b62f649548323182d30ee00b80aa9837007c0544c1787960f3418b92ab189d30161e583cd25552eee1e583cd243d0f6e1e583cd243e30141ed841d17a50f6e602803b03e616ac95a83cb079a0f3c19182f305ea03d400f863f0afe192c1388bbb1836322c24f83db0ff630ba1edc3db03e607bc3b887e5102611dc2e785d109e232649608c7e980b0b841e583cd243e17ac5fac32317952fb614b81fc97a313cc2164bcfa18e17b25dfc055244d2ece2e89105220d098e3c28262973b15dc30043dd87960f341e7826b258609a20f9c3dd03e62e742c8858f17e12e76630859d180907ce1ee81f3177d2e561628a368bf315dc2fc476fa1560502173c59f0dbe19a20f9c2e703e517962bf866a85cf0f2c3b782e717e230dc2f2830518d24a7c6284b8980fa4b32173c2e70ede2fac5c48b91a5522fb25c4c3cb06060bf4604929f17dd0b9e1e58b9105ce0c1417f8b89173a0f045ca4ba1801a00640914b9d8dc22e569548c4697134b1c63c841319290b9e3b792c717120b9a5c8c76f258e0c3461d8b8988263102575c3cd06d907ce0f9876f0bca2bac5d08c0495d74b1c5e8876f258e0c342098c3a8bcb2fc4172c30d186d07ce0f985e505c91dbe1e583cd079e0bd4179857900320882173c3cb079a0b9a2f5c3cb079a17aa2f2c3cb079a17942f5cc69255630da2f2d2c707960f3420982e798764aac63c42e587960f3464a92ab188107ce0f98c61258e31d42088c80843301f404f41f3979e2fd40f98b910432094417f8c4883e707cc5ce821904a20bfc62641f385ca17945d981f30b9e2e2410c825105fe305a0f9c1f30c7e190c17345e5a58e104c63642e785ce088c5ca42e7a58e2bac01d92c7079a0f3c02a82210ada15dc61e81fd0eea207c17386250826308a173c5eb08261ac463c8c6f095e19a20f9c03b07b617940f983cb0ede1dec5ca822303fa0bfc13f82e7222a305c1288b88972b4b1c10c8aeb88262e52172c03b07b617940f984270b9a0b9c172876f0ad61dec40f90b48bcb4b1c1e683cf0b4e16a4110805517290b9e38883cb0e320f341e78c3d0aee1794110801704d10b961e583cd05ce0b945754c3d87960f3c145827f04d6304a5fad2c717e22f462098bf4979f4b1c20d842118a92ece1e583cf171b178c049827087bb2efc9638bb30b16168c2d083cf079a15b410d8223044201541e5856f002e15c400c82fb171a00341f88bcf07ba2fd461d830d18f12f3e6028c9517430c3462043dd87960f3c13883dd17ce306c1868c1487bb0f746048beb097a0c3c5de43dd83e216a41ee802f1742311464c84ad0b9e09fc64581fd0c864a025d0c30d097a0c8c5e24b8d97422e141868b8c97672ecc1f990a107de010425d8b81170a0c8c5d04bb3979e2efc96383cb0e32072c1e683cf07e645a485083ef001a003c00884ad096a4b2411085770af210e417d845517a230f40dd81c1032e31cc6378bb309e6288a61ec3fb08362c4464384f3191d2f3e1f78065177e4b1c0e381cb03761c5425684e113aa45a403380e912e12ece5d98bcf02ce31ca5e8cbd117f20c2c61e52cd80161de2965c4b50ac14b2638881c1095a12d428552c7879a0f3c962c5b700c20882961c577002e0882960c5d721bd47d68fa8170a57f133c20652bd899e4aee02b840c810302042e8842ca573168c1f744c18b46130295bc4b507ed13062609066a56b0f2c1e692b38216195417d52a787960f3c95352b186aa2a225f2c3cb079e470a5dfcbbf17c94abe0c683bea55b163431285eca557192c17a4c0f80fa0282261c4c3031e01ea606c01f02451d3e3a78774977f2efc60682ff181e4aa61e6836ea54f021c13442e985d2204a952c5a307e94a8e08081229823168c25d83f4977f0f2c1e682f5243e192c5df832318214a8602090a0a53f1b841e04219879a0f3c02a82188c5f1824317529d875a43ea94dc69910294a663d087b0a3431cc40ef82dd234146ce8d981fca52b15e42059294a52f07dc0fa82aea52b122c270464f8ca6193a949ce211fe60c8c75a52918b4645a2947c739251b07a42b0528b8cca199c886444181721102893c15f0d5a142a392c725224d4a260ee806708ca4582943c0bb017a00a28bdd17b07b14a163408346a5071ccc0f084650ab5132e096867509954a063bd876ea4ff3e5420a8f8ca4fb3ecc6a4823b1de149ee11f8e9682e70e9c0b95279a4f249ec75b823b1ed949ee12482431d1549e66808d19047a334a408c55b065e1e9c40850d5810e07dc86a5277810e02ba516c46308ae28b2874c1d7029614548748556a4b70d6c92d432f86b604ac33b832ea4eb49d414b82911d2d49d66d3828b1af949ce9398d9b051635c2939c29705223a2a6dacdb505123ae2938cef11f660a246e940f381e62ce2937c5c3024d49b609c84e0a4d7) (ReplayFast.packedGroup 6 0x33bc1988bfd0af2087a036c26d009b15dc10e404b8bc610e2016c0450082011c0158011001e00342c585710b4616841f6804b005a1284026806d1a9a42645fc8caa80db00340078011005600b4250804d00da12842118dd080db00340078011005600b4250804d0ace00340078011005600b4250804d00da108c82a406d801a003c008802b005a128402682430b160a5c0fe87790e961d44250842b022a045c0368005013510ae06980d51f45013682f804d085517c603f809e885737546a58fb501a603b431b8976809b3ed43139052805b15c42c58bef07c201342c5856d085617c4600802d0eff108c72c402d8ade162c2b6802d0846379a016c02d0846392a2ddc1550a1d00b621c843704860a5c0fe8771083613c43f28641005a11e4264840d0846390a016c243052e07f420d87790ea21264004802d1c86090c14b81fd0ef21d44016854d081a111c5e98e5309fe135c2dd45f1980217c43bf87cf103a238c1ff8de691c70a446ed477f8efe10f4205841b1bc917c62e6807f04860a5c0fe87710ef21dd43e78751103e10b401680a10be213c428b81630d6214fc729442b8ade162c2b68d651a9e359c47184990eea358440f842b0836356a215cc15174e2e94205840d09ae10ac6ae843909fe111c2ddc1cd0abe13ba215cd5f07ff173431185ec809715bc2c5856d00560044007800d07c22e2402583ff0b7635946a78d6703da190447187710f9e1f9460b8d5d0b9a204c2d48d5b0816103421e84c908ea00242154c17887213c4238841b099210346ad4c158516354a471c2430ae2162c18f830d03fa35646aa827f11c635422ddc5bb1803108c72b48e386fe0be22ddc56f0b1615b42118de708463964121829703fa1dd440f877103da0f8432088e30b76106c60045bb8b9a204c2dd85ec98031904121829703fa1de43a887710fca390420684c908ea00246004c09877a0be2600c09f01a6380a471c64104860a5c0fe87710fca108c21c84f108e21324206841b1c851e2e35a852487ff0f84026ccc7195a332464e8641009908de17c837506fe1cfc658404d83da15c42c5830d063e0c6465a8cb9196e0bdc17c833106ea0dfc6578cb10b56173c882873e809715c42b7858b0ada00ac008800f001a03dc026864100960c8c6728c9f0642335411b87ef0f160c3c66882f906ea0dfc39f8ccc846f0f8423a8477099213c4206843919b2336c2d4807f0b9a238c1ff90d2809715c42c5804b046e0c8c18784231d491dfe03f85cd085508de191877f0c8203dc2b8856f0b1615b419091a705f208dc125841b07c230043c487ed08ea11dc26484f1081a10e46044c0198020cc493c477f8ada162c191864101ee15c42b783e106420c6c17b82f90efe1fbc23a8477099213c42068439083630261ba8eb31d7e3b7476b833106fe39cc74088e30b560a145d9477f86ea0ca43c587490efe30041988eb91d5e1cfc1bf8e7a98030dd473b873f1ce20dfc735473f8b9e0a14885404b8c820f84025873e978f0cc410f477f8b5648ca025c32306420c6c17b82f91afe35cc6b8832906620dfc6b48d6b03de16ac11b804b0b9e446a39fc30f064635ba026c5710b1600ac008804d1b0232ac39f830b1b591cfe6c083171b6e375c121831d05ee0be46e0832906620dfc6c28d970b56012c13f820b178e07f2026c0f70ae200ac00883e1009a3bd46a681ed04860c5c7fe830b1fa60c7417b82f9203a0ca4198837f1e263d3c2d5804b00fa082c3bf873e809b15c42c5802b002201346738bf9852e0c2c18e8d131a4e2ff417c8cef06ea0dfc1158bf919f92ff618b82f70662346a026c5710ade162c2b6804d0acf108c774404d81ee00ac008800f001a07b414b824303fa0c5c3b887cf0fca0c2c18e8567000a012c0268c010816103421e84c908ea11cc2b484f1087210ac5fe4c019fd63f245f58f0897fb3fb47e58f0b17d70cc417b45678fca1df40158011001e00341f0873d00fa01fc5f582f705f20ca420d8bfd081a132423a84730ace13c410584391e160cc47f64bfd9e8a0dfc8064beb801e00347e5843909e211cc264840d08363f225c4c5710b1600ac00883e117de03dc5fe905f1de637546a5829703da00ac008830b063a0c5c5f58fd120363fec19882f91e220dfc114804b1e9a2e240fe4bfd805600445fe83231de12ff62b88bfd064635f25fec0f707c20c8c671830f06420c6c7548ec71d6e0bdc17c833106ea0dfc73a8e8503de012c2e7828500fa48248854bef9cca399c6f58cc51ac60a5c186831f06322fbc70d8e331c4a0be4198837506fe37bc6fa822917f3173c0fe90f922152fbe18682f71c352fae18582f71fa12f9e341926c97bb007c0574bd9a25a0faa5e4c22503f92f1e3bf8772978b0f545e0cadf0d192ef641a8690975b0f2c94f47c78bd60f6c3e38c3706162f2a5d4c01f01551f1e5d485eb07b61f1c5d6830b17491f1e3e38bc1178a12942548c3f177a31125e0c30b25520bfc5e347c7a54e1f1c5e092a7061630523e3cbc90f8e2f141918c4497931f1c186830b17c11f1e2ce803b07962f245e283eb0f8e1dec5ec827f07821b845ee4bc997920c2c1e5929f1885190e07c864297b3167401d83cd03fa0bfc111836d178d2f2613f830b0b3a00ec1e683eb0f8e1dec0fe831704460db46194bbd8796064c37183c28c87))) (q (q (ReplayFast.packedGroup 6 0x7cc11482251715330e32782f88aa3154406081cc997f076c0a04cbd83ea0f942db90e6924b12bc93648838a2a155a440c881110616223ffc1d503be076c49247e98ffe1fa265dc1e303b627ca65ac5e3012614cc21c4cb18c2a1622657c73321b532ae1699182993b021c1374c998e121c3c3734c9583d203ba647c1d52399321e16982dd12b932061ab835513e531fe21f8b1498f314ec0cb4c758c9619aa639c37f068531be39590e898db1b941e44c55877a1baa627c18d23453136533845714c9204e0208812989309448954c478afe15c43004c43810e09b25c4c4971711310619882f4987f12ec9024c3d832201ea61ac35f1867050460bd16b07a9300600f812497fb03fc08e4bef80661644144823d03f92f462c881fc976717641374b9d83c61ccc88783d897071fc42664b81807e204e12887fb80aa01da1fbc04707ed190e27986428fa3192c2e6c0ff05f110b689d8690800317343f487430fa21f0c216800110651fb62a7855108011f562b68b9c8fa716848b44789896a0fba3c3c64b05f11db622e89da8e9b20dc348474786fe0efa39fc03b23660faa39ec34706dd17b602384bd0245169e05c91d28ad71024203800d0ada42822a5c33106d5149e1f490f28857152c2a784ec8853175c219440180ae10221fecaa10a262a7a1f0c675025a1cb41b483d90f6a1d7c3f98837028a08de266841b0d21080e0fa825483db01848c5409d8e6a4332005c1b52311001e0228041008e0044007846d174e125421486410016001c65680f70c7e0c8466a84b519c2059c0f682f90ca6027466d8437087213c42858477036a42043f487ff19ba43d449b84650a4d02760208047195a12d432084950056109c04e41ed99c211b41bf9127199a10e466d84f30ba211dc3ea8bd0800f10a4191800681f3013c104400788520104023863f085201040238007063232da003c00f008e01040058401000e10a42cd8641174e12540158011001a03e40fe87710fca11dc2788439197a13cc39e40f984461cfc2bc820305ed001e214859b03da002c3208ba7092a00b4020804700560044007800d07c211b407c80f7196a1004003874d0ee220740fe831f063232e465b83fd087210ac2f68cc70e8e15e42d3823705f21e1c1bf856b0b9e32c23a3c2230e7f33141158bc7195d10ae89382f304070cc41018cae87fb10042cd831f197207f40f6864107c232f42158cc70bda330c3f684f30fa61d1c60b87430eda11c42d384c9081a0ff465d45ed97de32c465987fb198910ae2e685f10bda0b6c6594007801e011c020800b01ee03e465a800708522e9c00887850efa1f3c3f2831f063232e465b842b198e08dc2bc8789087232f42e6873e8f13190424a8041008e0044006846d09e211c4264840d197612d489382f306520cc46628caf0b5208ac105442b81ee011c020842900160c7c65c87cf001e03e465a8b8317020044236842b0dca1b6c66187ed197a10e489382f90c9e1e2466247ed982e2f423c4c437088a32fc20b8cba885700b430043c3a24e142c0aa83c288030a4c13e8cb917fa32c2005c429174e0104023802b0022171c215800b01f203dc65a8cad197a10043b887cf0e7f2f4439ec4b5198510062cd857f063e0c6417c82f7197232dc1bf8331196232bc13e81fd04070894659400b974e10a4215857f0b8e190424a8041008e00ac008800d07c21cfc6568cbd03da166c03f84010ee218fc18f831905f20bdc65c8cb706ea0dfc1988cb1195e09f488581fd17661e24101800a880315dc2e383e10fca204c39e847509921004619473f974e10a419180410856171c3208cdb0fda1fa43e8873f17a301fc5e847ed892a010423b84f30e7d1d4e13e8cfa88570034008802b008e010424a842a8e7f12d4670442b885618fe31f830d061e32b231fccb506463342215c5e30bae15fc2bb864107c20be417b8375085632b46728ccd01ee0c6c0f8807d0e7e334c3c483310fda002c6658475009e13242068cd88857178c2eb85c703da0c8c2cd8319198e32c465b873f06621e1c657856b0b563312214c041008e00ac008800d1992339c3a98d4d052e10a43b8842a885301040238cc901ee339c5d384950ea6353418e8d27186a34ec008800f0f0a1f941858d13180210e427884770c7e10a2600c57f0bc60be467e83750e7d1d4e0208c351a76339c0238cc901ee2e9c24a802d0022003c23685d7087213c461e87850fca11dc32185690c7e344c18e8d2718021d4c67e910b06ea0be261ec00f0082339c0238cc900560044006877106160c746898d270ea610aa61ac00f0082339c0238cc90616344c18e8d270ea630d46a6802d00560044006842b00fe1dc43bc87850ea202840b181671a8e1b945f78cfd0ba2442c1ba83c2986b01fc02080471992339c5d3802b0022003414b8c350142059c25a8d46986b0a5c3a88779085710ac6a5442985f20dd41bf84288ea70a5c13e8d4d19fa17645fe44298e7e33f204ec0f719ba336c670807f02ce13cc23b87ef0fd21d4c3e887ff013a10a422f85269867103465d4c178b8e1744658826f06fe0c3465a4c1586fe0cc41794c018bb22fbc893826e97fb0dfc1374bef8dca238a5d3c02d07dd2e963508506971313cc58e48e38bb218023a5c5d90bf9159e33f8588885716440fe830b062e088c1158d131a36) (ReplayFast.packedGroup 6 0x4b1e169922585a225da3a6c1db0e99488630e8257041e0aa46a691bba58e09e47428e830846333257dc70f0e1246ea4b3c12d02562bea166c1bf259e0ab215bc2cd12920adc4b342cd85760b3452650e980be135c2064ae595ca07149124ae58e321c5c38981cd24420d1a571c2b915c9285650a8ae30e6643a297bc1dd25ed4bf616882b912cd4bde33b812b0e564bda97dd1cb14cd4be616882cb12914bde2ad880925eb1d7c3d18837065a0504187868c9ccb4bd431486271cc94bd672b86251ca94bce08a865f064d4bc68668aa29bdf170c75b4d299a5237ba977c7210cba1a32976c1db08ae472a975c72b03ba156a974d2db0aa1336e0ff8349073215bc2b6870f0c0a0dbc83c820d0c3e29e466d895f018203b40788c43036a0794973c397077d4b9607680f1089e07946fa52e386c20d2c54452e1a1220834969836324114b661af927085b70dfc64e42c982f6029a161c2c905860b6c4a74c1b8086306a96bc12b237128de03b87190e2e005c87b92d921f10b2649d82c9146d433696b90cca5bf12d48db52dd80c2102a96dc08502f602ba96cc383236943368668ef0a5af189c96b52c79de24b1c67252d78c4a3b9285fc00f217d4b560698954a5a70b1c4d552d1858e29ba94cc32f25320f52904c2c714f520ee0f4856f0ada3be490447cb8d221f2c41d52cf8706023c8da52cd870609ba963c41b1db91d361ea874d0f694b0e0ed91caa56b1eec1ea529f810e0ab294ac1e503d2282a940d1630ab549ee1fd84cca4e30b74494526d858e0b6451b523383c6472a904c0f123cb030430f51d38836108481151cda29e436478451cb8e6645fc78451bb8a6a1b9a8d9c2dd12c1469e7f8868720a946966e780d31a81462e55c865d156d306e0c68c1b0239417e16382dd129d2f1e5e3918b20bd10b6216855aa3173b1c147918b1545281e08a8a06a3470e6c546518b8c4e3b928c4c2dd12a9458633b8690a2770b4c896c2cb14bd446e66a841f1d85443e22f8aaaa2170b7416c893aa20f054c1c95105954643ce16c8a3ca1d743cc92990eb13fa0ecc53e50f3a1e643e453e83a114d943e605f82aca1e7258c1d08952a1d70e540df82aca0bf2f1c7784dd5901620a43154bc78ade2f1c6ea862520be0a3c13c901d1d5e39f4043824704da0aa412a8a5e9d830d841af89f49cef19741b08fdc94d30b4c5344dd5978e3b241e88eb898ff0aa430f4bc78ade1c645e38e770c4a417c1478279203a39f4043826d0c3a0aa42f782571d8237547618c7f1d7d436e05f901f83ca03c273bcbc70ade1c6473b901f0b463b2480e82751d0e021c136861d0552095c6ea8e4b1dcd407e73b8bc70ae615bc38787171d9240742d28275008a3a1c64e8087203e02ac057825701ca19c4073815324aa040c1c94e779cee168c769841d1dcd434e04380aaa03715c42b7856d0e1e406c19882f70032055c11082a9072943363148ee6a18f0e6c54a4e779cee3b2285fc01700e5407e3878045203e3aaa85acaa7074a2a3273bc70f0e121ba473b509b82060bda755c39524a6056c0574e77875a2a9a5e3cbc70c4a41825e3cbc71dce18a452f4bc79d9208c41248e771d563a1c13a8bc6a13300f4055507383ca0652830ca5f05962a8a82fc6251545410602b840aa03b4074147828d1afd40766b982911d913aae2b7856d20392f1e2b7856d19ca01548ca8bc70552406c7558e8706ee2a542df8a96a04f02fc810c1e501d1407e1548c42a03b0aa410e801704d9406e387839107260aa4806c08f04d93fb6154826a9fd707748b046f585721bd27a7c70f24a1085e0fc821685df16141774cdb83be336a7a6c05d20e53d1693a92709e5f07648f24f1383be4692788c4652375220e0eb888297db00cc5f6409d87960272785c03507d50ffe2c683fe9b6f0a146db4d2b826a34aa492c683124932ae1d78caa905707548e541f183e220aa784c73320c13bd606090be9db3153484d4ed7836a06fc0774e738b5216ac7834e6b850e09cc7974e4b882e107476648b19162115c45b4e4185720afc44f4e2583f207dc70dc3c11c2f0f24701c153072d37d602291709bdf49e411c824719c537562ba85730ada00f402b80af0156103c07380e521d936de03e85cf04c1365e27e84389b0b46d4134412581fa04926c0c03f024535a62988d68865b19dc1964d6f810e020c1584d6988f607260aa850a838f071c0e481b7037a43dc6b1c04100e5358618b831b19cd0d66035835924d53516389870f0cae44f2699cd450846105c6994d45a08210646a24d5d80be10226adc1bd036e065a6aac01902664a526a6c5af0815351e02d81cc9a7734ec4ba845b162534ee232845712d934b6696846508c625da696c97508ce2ce2695c213068934a6032927904970914125927a99b70b141e990eb223933460f280bd0399331e6948cc719b6106c6684cc79a52331c69584171a5934a66948cdb1a763342694ccc71a5134ee66d8423203d3346668902699b7107c66d4d358826107476c4d319a62104c20890529a63411c20e903c841316ac1044d279d4a3ba41878de699fb33f418583231f9933f672c830d1c3133be677830d06163922677ce1706463f22670cce11fa20c8c70d4ce1861a0c2c7334cdb8842105481c4cd1884610648104cc7998e34fc2098d30998f10742088d34998b)) (q (ReplayFast.packedGroup 6 0xb0c6e3d2e104a9370e04280890aa243a42274db788ba496a6d8c6bb0d6e3fda555d2d30c3a26c2409c3992036431a0f8c1f115451f6e93384ee8f9b0eac8e641f18aea012416182bd01da20ec3b181f104b51d8e22c8463155218743abc2c714ed1d563b187cc8d0f03c40da81e5058e1a1c53b41f186920b1c0f8474181824b9466341f18ade15b4387883b03e2187c6218a77018203c40da81e50d0f27f40f191cb07320e7c1ca8a6c83e3095c111856f0b16187410782a91a9a07c46a045c5828a42ac346404980921874910861d0b534c6c4af80df858a29e2024c2bd058601242b7856d0c3e037c145908d05120aa42b68f4504ae4104103cdc9082e373a0e3c139068903e66508d8f0836364a06fc2bd058601242e2931b12be2aac22d80b70ade15b430f829f0446162c3aa90410b5209541a480df17da1dc43c2877d01f2257c22d8e730c0a1c4c4dd820708260fec98e8f05157e01040e384e1095a0fc2103c45b016e3c1c103844281bf09541a480651b8e373420981df1b86037c2d1875713763744191875f028516a62b690410ade187c14f82230b160aa41068251150e1a1c5f687710ee61e143be87411b6e03e479385a91e7d1a1e6e38dcd1b62104c6e185a31ba21a1c5644755853e0b0c11182bd0b16096c12b82a90eaa2fb4069877119ee1e146db45c5a636257c555845b0ade15b430f829f0446204a103c2070fb61d7c79745a986ae16a42e248138b1615b48288dcf234a2fbc82087710ee640ec3be87410b52104c98e85c520523c3c2d18813234d3c3625c8c3c81f315bc2b6861f20820a7c81c8db71e8e0aa407c8f0c824f1ca4093531b85a64622981c01900e535066a09051083640ea978c2dd12ad488e2118f4a901711943958850865335248198415208908163878709077a1bb20f8c6251a7e3d1c01781fd0ee21e140f890e320910126024922505a6012616192f10092257c1628a790652094430e8aab12be02dc22d81df00ca025c06f875910161c5c10292831585012697882c3057a417c024832890a307842ad909f01bd03e62d680f8865300f42b8870f0e26488c03990bf003201441078d2b246e46d40a982f70725081601e8073217e01440299237236a079c92a404984a2417c30e91b1053e00f411185710b161c643878717244601cc85f8049003201440299237236a21440a983931cca00dc0fe87710efa0bdc1948205236616f478652f185864bc44af82c514f2096c4af80970eab187455589bb0692116c05b81df0c0a019c06f87570eaa1d643af87d91016110c1fd8abf02864a0c56184e3022a2ad2978c2c304b60b0c9788256a5f3064c64c52f1a0be4b1e106836ea363119c22c8956a25b0b744a8474fa61e49b452242198066086431fc74f03f90b0e88282bd03f644141698a5e827b044409e42c18c7e33241858d12828f00dc0fe4143828e068c0a14171835205c215bc2b7058629144af82c114f1442e97c910b148a0b5c4af4c738816031c1564bc7a61a018430e8d4c95d315bc2b6871300aa0aa47f68c7304410af697891b115d22f1c15e912d258e01bc6bf856f0ada1c4c12a82a91fda187c110837f01820d0c0db80eea5ff15bc2b68ea3a1fa3a8a255c4ef09da12ac2704ae9a3624c8c896806f25e20af42b7856d04aa4bfc9818c4315d24c82981c2550c3a0aa42059303082e4c6a991cbc7244646c2990ceb904f239ea98ac1570ce14c4e0c983c8a61300f4989803d21a60ab274ece9d061e377a116c247045a39d2980c72d146d0d3e1a7836306a2272a1a7cb03069e27d24a4c94912864bf622e8946a3630af412d91b095d30b4c15c836115d13fe67fc8ff10c4a3fba910c2d325f947961658369134d332e02e821e848b09141168ccaa3634bc415e91b119a63adc2118eb4a36320e497c930f017e187486680f12612203a534c2cb14d135fe9808d7e9d4747940774a3783b646c215ed221146e4c542b6806f25e23a8c7a29311219a105c15e840b0c3a4c7e15c8ad6a63b013c10452e9a202169476fc4b507e13a8e5e39221262a03940738a3700e20944978856f0ada1c64751861f18864b3c9818417263643a49744ea38ae61c6438b82cd21f2073404386030e1213b486585609bcb3b7c6f2830f1d454c6e74082791db90b2604282c8a62b488451b8bc7262a4bc298cc08901554c5e1688994a62b09442b69314859f0b3c7695223a17e00f41649222a62b433497e861d262a3d14988841720820af298ac2cd244742fc38c8717007a200c91142d5924a13b2167c2911ae90af66bb82911db90ade15b82d5057a0b3c49e52f985a64be2626c03d25b528de98a8bc724424bc498780bf0c3a0d241cc8c4d01ce00f43fd8a36989b4c3c05f90cd01de073c0f482cb18994c5603c9220a627030c05553119dce0a446bc530f85a64c3a910d2c725e22f1c910912ca60b106c6bb52218ade095c076856d0e1e488430f8c43018203c40da81e5077e41e41cb512da60a44b49785303a6063bc2987c2cb05722932986c06104394c2e665823119c5313662692faa61315bc41d92ff260f0b2c626530585a64bc2963d2c725e142b633b90ad1e5d35fe74382771afd4c0e13c8e84a53f030c94f5301852209e46b54ce78c7e339a97fcee7259e0a441548c431af14a6639681db25314b3e77382791d05) (ReplayFast.packedGroup 6 0x2d9c09683fb028a28dc3ae86f31705214e1cc872d2602371c1068966908715b430e90410b3e1c4c56084e3142a07a42b6861d208202fc038806f00ca210c09481bd0266214c9808b3e942b0da41aa8b0290a715cc2b8870f0e120e641ce83af0dd6214c29c83931439210e2ba85730ae21c6438b871309c20424338884309211d5e7838ecd0c560af4024856d0c3a410405f806f00ca167c38984ef09da2b043ab8b71247e2c0c1aa812b182d1d5e3ab83690e1e1c2457f812b26020e641d883af16e6285451a475786d21c6438b8aed08ae1d5c5798a2d02560ebc9804aed86d24b0c60b925b073a04a45748aed03ca4952783cecd0c564c7a782d221041a04e45f383470cbe04540858d811c9238fc2098e669dcb1f647724ecf83ca1542766c62b154539ce0968cdb218a051269fcacb141a321e29083b32399285629d86ea8c570b4c31590f28eaf079450a80ee8c571d5c16991b30eae321c15e804900ca18aa417c35722c118ae39885e70c0a187416991b10b7a18ac41787bb104e20dc3af927125b2076c0a1869306420f52643d22120bd1d5e3ab82bd009215bc2b68071190e187c69f85fe9bab116454c4dc78e321c5c1cc82cd232e28da69fc70903d201c4037859f0ae615c4387856121fa464469f86e5015e0944106801f10a63ef26e1c36f04a934fe0f490fd23224a7c0574d358a6a13aa65dc7090ac1321e0f48719018203bc3aa80af232217fa3abc2d30ead2b061068dd504a91d5e02485e70eae417c30e860520da321c6e891b28eaf0b1c3ab842d885a29dc30e845915512ab6698902a8fb334d476747578092179c15e80650e6216842b686050e261d5c30e90411a7e26f465d8ac5155a370c57288050fb2371c8dc81af025604b42218a891582104c1068fe11bab3c1487c4dc78692371a69fc2bd009234fc2f38dd49a7f18142f38757017e01bc38c8d3f252a282c0778a1509d9375639880651a7e26e41b48aaa9a7f18146e847578eae374490442bd857a37548304cdb825a336a66ecd3f049208f466e4de582560cb269fcee5047634fa6eac2bd05a643ca6e8c5bd03c6370a49cc70f0e120e641d786eb0a7224e2677c3a92465336e1fd867509992ba64e58aff14320ebc961481183ba2042572c72f0ab52b8e6708dea950333bc6f2450d8a56143253cc25714eb08341b7825a942b15d42b991ee90770eac4ff4813875648ca3b1c1af08851d3e5428a8108ba48ca15ec0490e9e0af2093c5bd024d1d3e2d08257041e18746a68cc6857b1d0415e85a9a44216a23a0c74f261e49b415f8a788d0f108420d8ecc857b15b42b7861f04ae0af441d80c10e1e03b43a080f1012e07b422281b503ca133c28782d315c60ae41d48a14878f337476784211dc90af615e80ec858726ac16389ba857b15bc621804904ae096c2b6861f1076168415e856f0ada187c41d8ac30e6626ec1a480c101e20794506881319b648cc555841f0846400a15ec34901821c3c3b18686840f115c91941f180760faa024c56d078e18742ba82bd058601240f8828b04e60a2453a8ae920822b941038dd295cb094487c80710aea15cc2b780e7010e3274338815715ca0dba574cae904ad0f1e6e881f10aea0af41618049050e0a2c139856f0ada187c73983c7211a09b4049828904d6056c03780c10e1e03bc22781e503d2103457184cf0a1e0ae450a43c780e201bc06085750ae615bc2b687190e1e1c240738c431baa3ccc7a5841d082e3cf47a185a325d21d5420690e90dce19c4876855102ae0f1a739c57500920af40f8827305163c1a53acdd10aea0af40f8827305160b0c2b68a751ce61c242ba8049057a07c4139828b050e0b0c2b7856d0e32187c57180c11e0e07a42b0807101de310c3aa90cb1e6529d62ba82bd03e209cc14582c30ada29d4739c61d1ce6410412a82a91e963d0c20b8f489ce7094c574c2a91ce529d62a9857500920af40f8828904e60a2c14382c30ada3c1c0378255044229d46df908d15d23c3e09c84ec94eb039c53a4f078ade39cc62180ec9ce733ec9118f489ccb03f409d4dd598863d226e8c2d303e1373633b835b0d21370e3978dd50ab510b622e842c982f1ccc8dc4aab83b604441d58c17028507c60f88aa294eb0394038806f0aea15cc2b7856d0e321c5c389861f04421d54338813106861f2e08381cc8eab03046e141f18eaa07c2362c6c50f651d5622c842da5a2187454c41f18aea012416181f11b9a1cc4128856d085a4b4c4de8aab0c3a43e482085bd06920194389836f1e0a26d433a87cb084910b62ba8049058607c46e6842d06de15b430e904104a243e41a480650e263c1430e87550c4a16f45568ac107f640ea3aac61d03b629d45568ac1025a10943aa814494eb1cc40ed90b1153910b60ed857500920af416181f11b9a10b40f48731058e09441a4807100ca033c2b7870f0e1248242de856125fe42c49748c4314ea404487584e30a7201ec53981151cc910b62b687131ce61874820842d08b2118c554442d84a239cc87c8731069237444de89b90b7a078c21686770cea26b478289b49ba31cc41a4806503b6374456285bd21622af47828a850cee04ac8574f0584a215d42b98be702720d1c08589a904ca19c26e8c73106923742739c731058e0d2403292d314ee118c6e8d233063a3faa6e6cff90aea)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9e0ad826c96af071407848a98c223b32453c8a9114e44f254bc1c501dd29c68b28346916b0fa41f385071169156e45d88bd0b11037e06f8954857b0da492b865d1781037e212903516ce2d5c86580df0c2229c422f82bd152e0b142ad42bd86c2109415e8b6796ce24a22adc1dd0ab620243af8f2f14d50af62128b572196037c3088a7108be0af44b391a507323c9a8d2c4252196037c3088a7108be01241dc82c52466465e1cd8a6c87731834387815324a60e4c0fb826d05da0ee215ec4252196037c308872b07560af24b3c2c513f9204639588108773008c89e42bd857a259a0ebc72103ae0ee28c5c149074643fa8b2c1bd072d458e021811ca2c3174c2fd50ab8bba310a4a7c70f0e1242aa1dcc3b9129d44b60e885571012201c3af876702e305c40a0494f8a4219744a78556a1e74a6c34c83a7108a1b02875c40b17cd432e21292d0a1630b1c53950ab8dd241862e985fc99631864658505f80ca407a5c1c1d9170530ce390865b0d191096212905e8f930d7c4094425884a1f245528c33135d374624081c89b8f1fc454e4c338b7a1ca430e8a9906d21fc42718a9c8f932a944d787290c36012483086170c3a1c4c2de8a9b1532076c1b487f1153a431c53f867702561f2257dd0c709d52b966e386e893ff4a2c57d486194fe280c095867703a21f223f8c7f119b5204e0ed8c328f93045432f8ae2884b4184024842513722b142de861b0e62187430b871303b60da43e490c7218a2af403290b08f930da40ed8731150a04ac417883d106a20fc3b087a10f7632fc196830707a91d3e1a58812885b028c87e44258e5e0a7c21690610c2e186c30e80490e26078c57288090f9220dc3a78425105e26f2212c9ad218a431c4d889bd00ca26d42de84248e9f0a7c21681e315ca202441b88610e5e18746e88a970e9e48cc095928113fe20be2de882e9ba3012430e861b0c2e4184544c713218e13b23a7c1e315ca202441b870f0e12181454b8a890e9e16f46e883990d1e179c32c86b72155431e10690c5027241041a3895317cd218614f842d03c62b9440488370c3a1cbc83086170c36012438991b30b7a20bc896820d24e213b41b4813910c20d1a619c111075630ca862c20d04ad42ae3748a8a952f0da495849ff821e0e641d6839b13fe04545668a9703ca054c0cc853b156d254e0fc83e90caa1622430d2f108ba0b74430923305da0e6c4a9480f841a203a408c811240e496a846c17d015d18ae31582c0a0c343cc82fc6131545414601e80769db70774089916322712ef676d84151da11fc633a87f117791bce0fb81f521f11a4e50389b3022e2662347c6930de61a3a81dc50702ba10da430c86110be162281cc0490bf940d64b082c514f52d5e5ab895c8d8b1b149675025819a07327fbc65f23153f9622b8a04929f2024403883710621a3437c9112857b253c4aa404980920af42fb86369a4f022c13642bd8092184c15e8d2705722b6a693c2bd154d294669382b905962942693ca7d057e29224ffc111141e4bdc4ff4ce78a1e06f427046c585163f921acc12b06b10af669382b90d8904be05c812f05791b163628ff695cf0ae481246c59a4e0ae40248ce715ce18dc94785110bce184c3628ad89fcb3d241398ee695cf349c15c804915ce3f92782c00d002e07940574ae79a4e01243098f050c6e179c15c8ae70e5a0ec40ed83691e8e40a2782cd2700920ae4782502b83fe0952782c6110c263c121bcc69906f140a61d8836921f540961658a4aa0370ae44e04ff780923f9630989c09e8f1ed43d98837106219e2793c36925853c1656c8acf0762210e1b492ec8cf3197442142bd87f619e415e4a4f85960ae45274d279a4e2a92779c2bf14ed33b611e822519d91b163909257075a19743624ecd9de62a82698cfef1fca104c7f04d2780923c1431b85a10b3e18442b68f270c6e1684308856d1d9a410432e859f1a62349a79fc4ad09c13ce61d98a0a9e4f3b34820865d1e0f34c481a841720493c160248613147a0afc5374ef388ae2a6273ad19522c90926124822f047639d2766ccc725ba095a754c399256935fe8468d7e9b8f1d7c6c4c3990f6a0f5269ac05500e5349e2cf85a12055339e67380490c26255467ec2b912c9339e16880490c262e52670c533231d2e561628a6e94e30b145384b8380ce39ca5b3c2c513552d5e1628a7696070444571c76f0d192b061bf826a8ab71cac2ad494f88be2a6249ecac1127a0b2c15f894e927b2b0449d82b912792b0616b82d1172928d67a384211e7128be09c8346945b4a7c8da4a1d822204545174a078222281a4c8c06504ad259e0ee855b100e1d9c08892811fd606a4069816c927311a449c4957841a095249cc45d12ad18ae124823b0c5524c6670862b95c618ac779485399fa349a160c2c119cd210e35f86f90d191d5e3ab8d7104e636223abc28904ee39ea315c30f06463aa2221c65d158d0126024862b20c10af68de84428093012431589da828b0b44498404983b63b34168862b057a019402485a10b3e15b4389814524424c5c30e8ec1208225f473989890eae210c980812b12d2138c782898290870ec449c89968eaf0b444be899120da4bb41438ee4828b3b3431582bd00ca01242cf870f0e123c1c05f875703d217fc4218ec1028a34d437541458c3a076c1cc885316ae) (ReplayFast.packedGroup 6 0x37a240cad109021fdc1f483e70a0e231a240c6110c1a1c3c56990dd090240ea3fbc8c122791e8e2ee826a82df077428f88a9022644e476d828d100e06a43b3816e8cf319e4502861313b519e6309861d00921c3c3848a050cf225f437988b120c21e8c4ff85351242242c37681db0e5a0da475487f68f47184c5028b3f0c26281402486791162418430b861b0c3a037c389894f1312265c8c887a2932f185c30d861d0e262bea3d1c3690c26265c50c8a1d0f45265e1b481130f462bba4c4c3a916920da439681db07aa1ed43f98cdb16ba431c4488af6929f0b2c3098a5e916325f43798679140a22c430980df00922dc448b910d0596076c396836914ce28044a789cb1b1125f63098a05244a037a3f8c3af022614640b84679940a19e43098b3e8cf3012406f8a050c26458433c897d03b6186c30e872d06d226244cb8b5909c6101c5b48cdb07f639cc3f887f700ca10843dd80ed07aa45a41479022932f138c1b483b103b643ec3da88370fe61cb43098b2b0cea04b42668691083628da485c90119b6138c48549898092184c06f8a050596297c5a0861306d21cb40ed86170c36187438983b121f61ed441b89890cb630cc934867715de431c59549898c262c824bec6790c26281430e80df262e0d8c168872d03b625f44cb902907621ed43d987f30f3e20dc4188cdb1312138c4c1865b18661be435f828b25e519e650288b10c26037c5b88b730e420ec41b481db07aa1ed43d9883101e620dc390867893971fcc309861d16a22dc430b861b0e26336c5b290c711222bfa4d3c04920c11dbe3b7869092cf1c840e881130cb60ee2458c61301be22c44b382d313e9259e45886130c3a037c50289e108ae0b2c4d3896713960d5c67748b18c26037c458923f140a29a44b38a1519dd259e4ab834919dd22c6309861d01be259c50288b11412282e22b8b149413184c1b480bf0e2e154c50448b1916201242a986170c36187454448b1940a184c30e80df1162154c98348b1940a07744584a09a5ee2ba482f8aec9163184c06f91e50aa60dcc45892fb03f637ba502c2d301bd280633284ee92cf184c2a9861d01be41b41b18cee92b709e473e4935851236ba45ad2731b6922a676d81a9115122c606f8049051e0a1c8308eb89153044c8a048a786b60774395889107521ed47844891825619dc97a48618a3e44b2409c511098d1f360fb81f503f248c2221c3ab247110967838aac82db0d843e640df935e2a9406f816d08861094024860d251e14e42ad4425884a132e5ca895488db15e42bf861e82db037c0b683610092132c306846d251e14d42adc6010c6d155e08883ab02e111b6212846d0e5a138c4098aab025a019c4ad44cba196283439684ca846f04b433a81db0e5a0ecc87d8a370f6a1fcc41b82368997204c09684ca82e307440b883d488db259c49a416d94060d840b68a9b0e5a21820b6c3610ab6037c2218425009205b40e88a07251e1444295846d0e5a155a236cab10e5a11b40a591f507a905b60e88a0708861094024872d08da0f543da87b90ebe1da40a0814303524b540b6455b8886183c306842500921c3c2ad4855827213aa41dca73058a25622adc361079201ec503866d1fee38dc71490b506de40d41d6855a8f47076c396870f0e1204ac1dc8cbf0cb22b922abc1db0756204c1ea81a90f721da487f41718f6a1ee43af876902e1132e2718abe877304ac33b8ae281bf26bc55280df1541086629790dc81bf0ee410c80df06c2110c21288a9246618340f291a32482478a221d0cb15450ee639581dd0432037c86580490e1e1c241b0844310aa0ee44538399107604ac26586650dd614442ab88090ebe1e8c0a083070659132e2658890914f22a47934891914e44f40958813111d0ee6865872b10aa18440ee870f0e12281c1dc8399107604ac33b814115c61d7c32c88090dd614442ab4855941a3f94543444386c20864865842500922a8c277844308db0ff41cc860d0e1e40d423684cb87562242221c6110e1e1c2479391cd0a22110c1df86eb0cca22c4457913c88873c243da87f3239a110c457846d8e321c3c38b8713227a21540fb81f914e1110e38787130cca0bb432b846d090211f42658abb0a2a28221fec3ab073628021dcca0703ba3c243da87b90ebe1da40a0814303520194076809702da4bb4502421981be033c865842507722b0c779860d04322b1c92b87b310621ed441b83ad08860da4396870f09de0af493486f9157a444c6b483fc84331c3c396836903b62b1c50583b307aa1ecc41887b10f521ee43b487b50f3e0f242218111064a0c9c1708219201a2a4a10cc3b30d3205248e386bf02da165c10c43b986c2037c55783b909de432c212836f1546184445a8a5115163b3440848b5a1962a8c024870f1ba20f0485a91cd0a22144c45a8bc103f2161c3358fbc9ba3432c551860d03ca1094024870f02a637448e685110a2649049298e25116a2f063878bc1227937461cc924107292f068e68bc10a2237427f2c12b10252f061fe91cc87732a9c86580df155e2a8c308842500920ee485a8bc0877318340f2870f02a60ee41cc8e25239a14442899241116a0e5c176913c9a7f0d0c1a0813504392abe8658d3f0c223f945088aaf0756081a7f2c611190e0eb47f28f26a06b0bb4806c391201a0e4a5e0cecd1e4d)) (q (ReplayFast.packedGroup 6 0x3f9e29d86ee9e9b1c3c38286349a6b41c47bc437d8e5a06ae0f18d34834b0dcc1a141a185720e7412f87310c12068415181a50356491a0d0c7950f261eac3d8837d034245f23ccc5a708821f743cc4e4382ce05ac6fe4da7a2ea369a71cce390826390a698ce971d26105c7484ce79a62339c7f184111fcd3d260818f4c9aff35fc7a44c7f8bba31fa2c7c59d0b1d33de39b8cf68a1b1a842864de586b63792831c60b23593fb62ee8fec9aab19ec6aa4bed8b2e2fb2670c6a119c1071e34181c6a0bf16dc986505b877a48f25fcc03317f1403601e900c9df73bec1138e96978f16c45e3502984563bda806d191015d33a6674836706ca2772640c011003201da14cc29919013d26845900d211e09f46d44dcfa0523d246e7827d1dcd40de81b8297050a39fa81bcd8d04fe35d222eca9915421174551424d849a1e0c3da4299a0ca0a626e9c5db08652bee7788afb1ba536de6db8a4285330a646b9827f1b150a6614b82989b6f28fc51c8a47134236dc5224a0ba06e41bc50550438026006c03b503b80ae353281bd06f167140d602092b6a067104420e9008a06316849504f95a2d60f4a7c9c0551f2536267ca8d89226534f669e8e0f094637fa69ec4a7094a3e42699cd33209640dc20d8d3c9e9340a47a44d0d8b62086a124c2491a1931fe2d88c7ea05340a413f919aa05335e41428e8282e3044c0b85023948e0d5c51c49a39346298280dc9a106d2291a806d08b04fe423a7fbca391486268492d8a4685330a1414c8e7c9fdf343c1218e9899433284142829719993f9605f80ea9fc33db47b084211a01187e30f906099db128c1f543e183b60f82124c24919da4c2a674c9a506c6298211fc23f19d1163e2ca858f1de13f7e2c885970b3a40ca7c9c5b1043934367ef8d0d1f26333a7efcfdf223e39b27efc24304523bea7dfcd0d0482333a7cad133094212a47c44bdd80222f727c9c243045633a2678cd0f199e09fc6784f859f4209fc78d45bf8b7e2c0278ecf1d1efe09ec74b4f4b97ce13b2682cd051a123e7c79fc4211f0d341679f841d0846341279fcd0d083e3e32793c9e10c1a03c42a8805a9a0f3c9c6868d0708263412793d27f083610847c24f1f91da3c5e23188f09a2f185486f8a1499f73f8468b84211fdd33de29a85608b87170c2e08b3e946b28d46798cf9083a33da51aca35084633ea654cca91a46347420e8d20995332a42118421200132a6801841f20213286650827f193d2bee13e8f4a8ea732a43a98ce48f970aa4463465583f21f2a04fc65515f501f62e7828500fa477404f4f11a6220a2c6e7828926213bce74982971b453b067798ec09e133a5c78e827f1f653c1e78c827f1d1d2bfe7838aff1f1a10447ca4f079f0e3e4c2098f9e9de7418c78f827b1d313b6e14090651e3d3b0678b8f8104fe3a32754c36913b139de5138459143d39ce3c985a69cd713bc79f84ec99cf34c420e84171fbd0ee61ad83b88f5b2c8428f8a268f2f466412f87ad0f2e169a640cdbf1e6609f47644b018e5a339c1ec49c999022c041b489c89bdf396c24e8e3c9ba31cc41ec4db589c213b26c4d0b91c0d2bfe20b841d1f0927c657f835513e134d68bf90d699f7107c79d4cef83c61ccc8c04b67a27e2d9c8924cdb960a097c56a499d83c6076c0ea899c88ff13bc23f84ec960332045804c758b3e31d21bdccdb253906a619681a906f51c9632d851d0e49339e56f868e99b72b7c9774c3380e6095a027c04f04152f0625c84ee972b0cc412d4b738a4646125b2c5350dd52d7612d833704ad2d6632e842494270c7472c448b906a4bba242c485091613a23e5c7cb00511c5e38c87171426456c1104b5784b609545a8c03d1a692d2607f916295f7042c2484af78a561b9a499c35f06c224ca428c36310a1261601e80728cbf197432f898495db06d42b04ae9858e21ba428c72b00ce119478881af10a12b960cd84b903292b66477845711c12b5e387871319cd2b4e2098a808f971c6438b81030f952b3e0ad9314957f07a455ec0c101dd2aee39883d4956304a41a24aaf868609441a34aad9d821ccc555473d84a21cf254bc1f9020e19c2549c4ed02720dba545c72d07a92a267e683051dd129c67618fbf061a4052534c5af081d28de80986252021286632582f6942b0304227474d8e5a1d32509c05d108528365a08521144d282683c8256940b16bc203461f8ada187a031c01b002e0034109813100c527fe7ee8e1f061e3ee24fac36106be27723cec79d0f6527860db8b5693970474263461f8ade187a4cbc3ad1ced210e38c870f0e2e1c2442149898bb610da4bed03120b6104c82149658e321c5c4a7c0850106073202dc05b08151d8e33a83fb0ec61332485c0852119231e2ee826c916346ec139828b1e963d0c20d8cfa9153023c0e64843a25208823fbc67521e519e60ba80ae82df19e406f816f203518360da91fe8ab7183430044819cd63b0c13a8e8282df037c15c8a050cf22b5c33c8ad90ab61fdc33c816f1086284c2408ad49087184406f83a910862b3a240c539251d05be06f816f09022b54441c535251d12063968369075e2b54947851102e2044c568416f8e5a0da40e880df075e0f543dc880d00921c3c0b791cd110614442404807836e2a5a2adc60d0092156a11bc369046d1fde06f82d10fee19e44b247f78572) (ReplayFast.packedGroup 6 0x13fc21c800f2142318a27fc4fd0bb61d0c27f8b1d812210e23e1c3630f171c040d381b10dee42ba3c4c713088a13823a1c4fd0a8a150c2af8b3089ff13f42ed843309fe133c3a181cb0e32114a3a1c4ff09a6176c2a081cd011a365a27fc4fd0bb600dc2a284ff097210cc3a1849d16391d0e2a08b7b1692190626b8447039913fe01b84fd0bb613fa2b3c5490a8a150c5a784e3168913fe2a2854321be10e404684ff17aa12a459884e3163913fe2cc849d01ee1d0c3e18f0b0a822ddc0e684d708222ed227ec5db000e00dc27e84ff0f121904218878b09c6157c2ae852d1912127407b87430f862e1c0038b7d07ce00ac2a08801172e180c0e68447089213848d18566972f001c01f8b7f883e2e6a3c5c0370f1612545bf80f70e861f0c25c80070f122e1e8598bda96ff13f40038c8896931044638478b806e001c3c484fd0f161f9a320c641006d1e26003802b0f12318a400c013004a047a3fec00f18011fbe24a84ee8fcf150c58f45db806e176c21786408fc31cd431c46418a92150c58984e30a562c3458c865b162d176e2ed85df005619041f78007006e15142a086410b1615745be8c630e3a134458e878b893a3222320c5450a86138c598458b8a8a150c598447180ae26120fec04123a104162eb85888137033c039402d8bfa180430887350d421c7433d8566801315dc2fe4007805600dc2a28547083a105c211800718ae2e4c02b81fd17e6041462e8641005a12642508c5f179a00fc03980cf1852047c0b1818f03222ec462980330fce0a4c3b887790fca1d4423c80090135041602b8b79257a133c2bc8401091a448c0ac8011020a01cc27381e90aa107f620e802b0846001c01b81fd18ba12c45e68c6b006d07f624a8bf3005b03dc3f7877b0fce1f845d84007a14245a495083ef16fe001c5cc402b806e00ac2d0802d1926301c2118b9f23fa12f4238402d83fa15c42c58c89005a149476f8c908b1712b41f891fd00222e6c891841907db133c63b41fd8c46108c20b858b0ada1ff45a48b87172e0fb45cc81fd095a31c20fec49500ae4aec2568bb7052e00cc76f81fd174620043c54b99895a2e625cbc3f123fa00345cb92bf17312e1e5c38bf7257a2ffa5d1c4cf19092d2601683f117462d223fec423082e01148db8b490ffa2e8e76f8bb88ffb46dc2568495008a3b7c5cc8c8518e2015c3c587fd17452ee62928323097a2f5a5a4cedf095a300c2928bfe8fcf2fbc61047e1863e0c8c1868c53179a30e43efc18d169100ae01580368f1715142a1878a88e30c8c5ef40f78a8a151c3208470805715d42b9858b0ada15142a0854701ee107c20e841117362df463b904121d2015c95d84cf1912127432084710e861f0c3ef80c107d642cc015803517b62ee45f187e08fbf01cc01583ea81ef318c20b842318ae2e4c02b80f718f601ca07bcc63082e315c2118b930ada4aec2678c5d0c82410402b90e90a92150c06780c1191a308431480f70fce1f7c23540f78a8a151c23c847101ea03dc24a925f179932365bc85750ae615040f281cd23d631ee01f8bcd18d70c8c5f947e981ce1542292c5450a8e190424c85250fd211c2618c18f22ad14962a285430d6a12642924c2981fe0c3461c4c0b811200a25f1c94f01ce26125d1c03d00e615242a180cf08d6189c61447e18052039c07e4473810602243c04037806e41a46354037974642945f180412342326c850856d0b16325c60584170c4600dc63d80572576133c64684730e8607f41458c3088e711cc24a83f083fb15242a187770fc207f42358223019e01d2239c5450a8e03dc23950a5a0d231ac852906ea35b0da457150a5a0d212f46354bc98e7242921fbc4bd07ed2e8e5e48ba2a0d3107464b4bc98846325a5c6c59d17911e8e3d18b8d0f01012e049804a9e7701848d64f378e7218442b081b908a53856024863a975300445d44de3802600840554cf3a0d2088266ccde306460c3470a4bbd9e6e3cec20d8cf28d0f33643438bbca35b16dc2054cd999c6335c2098cd89d430e149164de39bc60c3c75051a78c2617cc8c6d18d055d469632782f48ca3005c061821f0be51936328864d0e39468e33d871d0ca213828d0c5a12141466e06182b0a31b030c13750958e421a648e390950d81461632386450e3946061288078a2ff1a8c1cb498d85ae077c22d918c92d726341d0896a854b02e4152517b87b206bc3da875f228145d60ef835523f63cba071c1df22f6038a8b5c2dd1ba14596308915b8e7218ea8a0c1d9245d44e68b58dd08c631bfc318513386d2435a814c1e520e61b940cb501f8c223bee39a863a9557030480f47fd8fbe1ff226ec4dd00be1032120c35f155508d68148efb048208d4736512d8b661c72502c1ed05661874502511fa52e00a48a8805505653c0611282391e014166009801b00e920b60ef83d688df145c23790588ec7181c39485bd0c62209c41687f30ec539568bd80e09c7338e472a47638fba1d8a547cf871f3a1294702495992b20b741688ab4932b26541688ac893070ea41cd8a8e92b3260c1698958a1bb16f434850cb8af2016a69ecd3d1f163ec42548e08a18f12947c441a18d3206822fcc56d0bf142e623091a0a0533db48148e8aa11f145c32d9134a11b3e2c2108d0aa1173e2c7d2849f1c1141be02383f0a0cb0b6430384590c61))) (q (q (ReplayFast.packedGroup 6 0xecc1d08a3120f62c2a223c6c1237e2a2a015c543005604fe22380f70e0a0004324813f03921342223c0f70e0a0004324813f0392111c281c7370cd9111e2a384d109c6111c51044d18002196438081a703621bdc2a18449944a276459d8363160504fe00084b701ee157427740f78a86143409f800101ee12dc58f40f78a8603dc286802a81ef157c22480f7099e1dba224c55f0a1a15040df84490a061c34268850a8a8310bc2af850d0002150c32085410e1e191c47683e70002150c2c485a3035a2ce42928b3b00ca16f43e189d88a83143409f8543163e157c2a0847b0a1606f40e087890e3a159e26a84528abf176c286c0010abe12dc286813f0a8e2c6a286c55f000212dc09f850d0a8a2d7c4f280010cb21c040d381b10dee19842b3450d8abe1434000466186d2108c2e2455f827e4a342af84e312de157c271813f0002196438081a703621bdc4e98b2300ce19822afd28d000219643808545034e06c437b85470abe261c4f580670cc22d822afc561036a4a3409f80010cb21c040d381b10dee151c2af89d500ce2cb4330c3690b89157e00086590e02069c0d886f70a8e25fc49684af13160484893836912d6157a2ddc5450a8e0da44f5444783621bdc2a387c913a904fe09f8b76835b167c319413f827e111c85d81ac8a4b16ec5bf8c62888f04fc0dc84950002111c2b0850d8a5619b2225c3d915be1a2a223c44b027e140c223849500024ae428644478e1a136c22345038182072c0e285410e3a140c1f284030002150c47685250b3e18cc696450389c2140c226444b8e2604fc0e2844b09c2000432483e90c2a186424a86610a191a963118b38827f125409f84ee8b7710742118b928abf1714211874c89ff148c3b58b7285cf044c8d6413f8002125409f92b909fe0b9c2958561036a0484267855f08a513fe27f82e7892a19b4000413f8c82125400085450b760b9c3c0844f0c2a18441f284cf0cc204fc59a46618b46428c0098588827f151409f85bd166504fe00086590e0215140d381b10dee318c3448c89083e20f424f8761027e275a173c49500024ae417384cf0a190b9e000849525720b9a320c6190806114a173c2e70abf1114286cb2f083a105c62b42e78fde12542a0845305ce0f342868c631912107c330450d88a613542a083cd0e3a177c20287ef083a108c62e8b930a1a2c7432042e788a610143f786a5083a108c62e8b9305ce14362af81e918be01cc24d803f17990b9e22984d50a8210745bc871d0bbe135c2dd8495000215142b0864105ce1b243198c670d5e188c92a838d13de2db45198afd16de14344b346a598c6114c3f784950a82107c5be8c890cc32e6c24f849717b6324401f855f0c8203f40bc811e8b7716ec32bc545166916ee37b81b1034e151438080010c9619642dd850d15c6275a286c3630a1916ee2a2811513ad14361a490b706a2271a082c3e70b3e04120acc1590051111e0df84470a1d0fb60f290f487470d6c85641ad835a15242a28467162203044b941ad8a8a2cca016d2a101d900062a1800107da00ae2a28b30800f11342278713038a1382000c007005a0fb400081ad0c220fa401585db1e3e19820d6c5470a8611342678b288003143400383ed005a00ac2a185db0d4a0f9400087810d5206fc48e86a10a1d0006016870f0b76001c1f685db0d4a13541f280f7006e1844387851100020fb401586fd035a069c2a18f1f144a2c14658865705c2462c1d18d950ec9143628680008edf1134227870f242103de28385090e1e213201bc15f2355001e2a4854307da2c4a000c3ed005a15242a385430002001c01b8b4b168e2d5423d852f174900de5c3802b005a0fb400380010a8613bc3ed80370f0211340df83e50a121aa4297891c806f001c1f687db09de000401685430e1e141c2978b3c800f0fb401680070a9215142a18b4f13da2dac07b878102de30b2000c3ed006e15142a180010cba2daa07bc5430a8a15245a780c1131e019c3e1400187da00dc2a48543000219745a94001805600b41f68b870a86000422683e511da1aa2000c02b005a2e1c3588007006e151438786110ede11ec2838c7d191212d407b8c6322c20004649476f87da1f9a330c48719611436330803689ff1cdc27f43ed87da2dea27fc52b15da14321f6c4ff0056138c1f78007006e318c24e8c8908220fb2354c44d0f02133c20181bf0a4a143a352cad70899149635286a90b1113fe2718b23000e138c01583ef168a274a27ec6110f0100b627e8b87005a138c01583ef000e00dc27f8c631646274c1b48980805b2e1c27e8007006e15142a18c91005a318c2518b31163e11ec3b7402d89fa001c648802b006e150c0168c89095a2c7c85184a7008e2f6a016c5490a8613f40038c9116261514598842f11da2df45c383e7005600dc2a08525005a324a3b7c4c713b22cec08783630edd2e1e2a1854716522dee0038b490f17151c59689d506d21e2c0328067233e25c25bbc49509d52d262a48547161d2d161b48c631303107c3c5476f8e02069c0d886f70edd159e27185450ace2d7c4f283690f160194033919f13012cbe63b841118c51d0e060845289ff324425184a718c62f6c02390a289fb13f42a285470bb613fc59345db8a8e150c59444ff89fa00dc294852b0a8e2c6c3308b2e89fb001c01585db09fa) (ReplayFast.packedGroup 6 0x2c0e5818997137e2c6e1208a1096072b14507cacd190e283a0d2c1a50c6e0132123d08508920ac20d2c98f009a2b7c3f681a50aee16cc2db91a7013a1f520d2c98f14aa410490c9131212e1764576813924ba09bc0d28b03048e08f4026898f208244c42ec925d04de41045899219212e015c03c80771dae01047a7839306623ad420e8eb096074104589805716362c0c763828d00f201dc55e81e5007e37ac0b28a0296372c4c5818d7c9627015c8284b03931e410490c909715da44c42ec8a5524ba09bc09c8b03034b0dfc0d24b03847208f44c790412262176490c909715da29540268adf24ba09bc3f68b0316261764137809d216e31d418f8ffa9627410490c90f100ae46048288ed71e9e0e4a581d04124323f645c090f11c660c2c7e1472587421c9257ecff31dd20c4480a4a5583da4864200404d931e015c57e807903da425c4c7804d0e7743c43a6438b87160c7c3f3438b871637b41848ddc87170c1c1908eac809b2f1c2248f3b03da425c4c783cf16261e0485b80570fda44c45769051157e01dc020803f190249742db84cf009a485c1e7838b0e761c72026d0b709de0134176838b14aa2c0c38e404d85f208640264b1380ae414476b4b1183c60d7c8e54b0ba43235341594b058db21b3438e4b038cce131c36c85a495fb48646a682b3017e01e2525c7350fa9263e4c78a4a95db16cc34192ba93cb1b3c3ea498fa0be0dcc116489f9afe227a116c98f045a2792571c05724c92b7e308903a8a1b33642864ad78ba6175438e4a4b94960ae451e4a8b82560d6c93548a190ba0b144504a7d929e4092534c16f12cd103e90c81c714d2103c15985b3241529ce3098efa94db0a9c8f48bb294cf44342c485d90561294e4a582cb12c1267e50e8117133d28de8f581e5039a03bc05181309467174c2ec91789463290c4fc8c87149128be4af910f158517962b785e488bf299422f8a668b1f1924248458d9fbe163c769858d1da127be75a828b1fe126564ca82d3236527b68388a3693d709b413482618bc20e4a104c2790542173c104800504c125ae2ec896a93cb263c73782311d6d271e31b816f1df6180216bca3d05ae25524c7c23d1e01262e1ab893e930f0d5c52949818e0e25fe389863a92d72ecc135808b0565259e05f82b2925f2e9c1f8492d818213f2412c5d9193918b6412862c908f0e6488888471db521061cc8841050e4072420c8411d320a4c6d448a9915224ec0358928915301a403389a090fb1a0c517484d9eba0c2c707450d8a1a3b52026c439009a10d6025913108691fbe186831f0646384a3f3c7e706160c747e247e79c6e0c1470e47db841a0aca3e1c67521b91e8e13480c50f451e2e6ac8dfd051237823c4c35523cd1dbe26281ee8edb0f2c957476b85c63ee23b2c42b2309153e2a791d48eab125403d8d3c8e9b04e434190b7068e08341b9470183d2022422887190c321d5237ec1e5033118c639487b50f6e20dc41486310d211bee4ec876d13a11bde0f98b85045e2fa2357c0b72171038615d80b501c11aa61878e9a8caf09a4135801f0cad0e96686863a83530e940d4468b84d2022c4544227844e08a4680423f847e3bda330c721040249ba32bc5770afe0be469f4647813e2f9a2edc373068916fe43e887b005116ee3898f93068916ae2eb8438869b0afc1a6458ba006400420b8ffe8abf39940e645418b0615d43004525a16a0ec41ce8b068a1b33647e3830b1c7d13ee2b6840c87bf0d841d6865d06490bee8f5819485d30b642df42e5a06e3cf4769827d1b890a462cb8bcf17d907be2868c1f058e0f2c1e784fb04d615fc1e68269003e0bec61b82e518ca4a9c5d78291222a31641ef85c703e607bc38c870b18c218d42d592ad0b1a2a1c54a82e91039143660f82e518ca13ec9538baf05220f3c53744fb85ca319460f83cb079a0f3c60c84fb04f229b4535850d243e1502286c50d18a20f341e78a6b079629b45e585250a830b8c61b45258e220f2c38583cd079e4acc6028c5b18d20f041df84a10dce14ec539450d879e0f2c53687110e160e641d0837714fa30dc60286e885cb307c1e583cf05ca2f9460c84fb04ea465a281c01f001e0472172cc5117e22eb46348bf507960f3490f82e489f707cc1508c1889a3076c0ef892e825f182c097448b9c86354c0b48d9c88971c9c1b08f4721f506a61a882e30cee1a6424587a10f5206a2224d05f01963cea173c6bf0df618b20d8c15503ce14b40cc415d8a2e13ea07bc3cf0c361c72015d13d0c75000607b800109c60572000c0f7000200ac0d3d1910cd900ae01580010cb21c042a481a703621bdc50f89d1161a0b9c58b415d80562d220acc15d02b104fe01e8c0a81ef15242a18b130057150c09f86f70362069c380800101ee1c140158547165213bc32c8d69089104fe07b87390a8e04fc271878b165a16f4595413f8002140c07b402b8cae0d842c585450a8e2c9c09f80f70e6e1ce432b802b0002112c27186688897000432c87010a8a069c0d886f70b46149403285c513dd04fe07b87370cae00ac00086590e021bdc271868d0cd220fc2cf87bb034e1bdc09f83d90c52324a09fc0010cb21c040d386f70c46189c225402b81ee00ac39b80010cb2192c09f84d109c619b2268c7010a8a069c37b854716c62d8426885bb178913462a285470732)) (q (ReplayFast.packedGroup 6 0x196c2a485ad21e508d61f383e90e0a1574283414182e223dc00383e507ce0fa40a0921b0a1e144438781490aae0e7c47d88e511c21c8432d8549212a1b0412e883122f2230c305836310322f9c1234173812e155c3f786390bce1cb40ea8c8f02e61da411a890311961524305881682930524003817111ee009c00e8023002a23ec47288670e420e9c32d81d309fe16fa0a0c3e507d206f427081c10a9a050428885010e3a18141b1c17111ee001c47d88e511ce1c8432d85470fed05062c28573000e05c4334816311f62394291814082e305c43f681a4865f1ca41d1417191d606948c888f70e5a001c013801d0046005447288950b7e14641cf836902e10cb600388e485c71ca41f283e90b5a205c33a86770e5e239a123c677119d069600384ee829b0f941f383e91c9a394421f8e448283009c1f1801507ca25f408f8246800f23dc00385730b020f8c1f289c715fd001e1f283e905c62f9c0a68141034a0f9c00385d1004e00740118015065a4bac2df432d8e56150c22383e307ca0f9c1f48809100a1d7c6638065065a221443b888910fe16f4303904b209213e440a432d9516233a171c4ed029b0f4427188e682830f440d283e507d21cec4848be711a6221c1ad832d029a1bc448b88d505c6225c0a08761107a43720a0c88703a20f941f48be711a604ac088814085c7234c22389130a8a1cec2c2802705ee416c46e869b05c61c0c3d38de4829b076c1f3892d11fe0d6c0958447122615141b187a1065e07fc8a388c901721d140a5814d112e21e446e43638e761d740a083d511ba04441cd836287ab0f54088889687ab14ec1de83d4865b221c1f283e917ce234c1ad812b088e244c43681d9065a1d74797432d90da1efc2a287a10e8a1124196814d05c2416c46e45d188ae118c480457b8a76131a2abc3e507ce243a224c89710da052c3df8744888f14bc22443d187a2098a1eac7350046005435181530dd612fc0ce86fd01550d8e0ed872d06c60f8c1f483d5186a1ed43dc810f106e20343468659098e144429d8535229e225a1e8c72d06c6076c096867507c60f941e886590b8a019466343d189920694276802707c600541f491910a6a272a11ac3e507d219d446241a5834a22f40d28923111a0d8c11a85850ae619ac1f183e90e5a155c0ed83a9113a0f5461a87b9021e203426385110a6e453c48f42bd8eae251a0ebcf151d1609fc7b741a5857a16142b985810af641ac1e8888b10ee1c849778835034a221c27188810a8e075c40a929b0ba1075e304860b1112202c43f41a590ee4bbc41a872107ca0f9c2a181d710e206944428697102a1814305892087a31e2c83585850ae619ac1d692570f6a1d7c22383d11135111e92b87b5106e1c9c32e9269088d1e2e83585850ae619ac39385568ba31a5c3c542bda0d616142b9866b057a222c393881287a306942e889151236144c8e642bd8b0a15cc33587210cba21d41e888bf0cea49a415e883d107e21fc3fa87bb253a068c93d48bf8b0a15cc2c0857b088e2204271890d110d111e1d6865d0e420f8c1f283e9057a076c33986f9088e1444263810f186a04a427088e690eb1c8443a82bd0cea19dc45f490d875a2b649194813a4ae1ed43dc875f101a155c44d85d1034a246c48a8513229d155e01383e3002a0fa40b18557023a204a2e8c49507c60fa42e884c709c6043c486812d197d21de2c285730b0215ec1f283e90cea19dc4408be710ed251e78a8e8b04fa366a49ac367190d069629881a48e770f941f486750cee1cea1d1c5bd07451efe05b80b50f7d1e2e1f383e90f1508d61f283e9025a04ac11a48c58cee08d245fc3e507d222fc5f388c49243113443f490f81821152482c72701c5235630386090f7f23fc1e888c88ba3241429b889a84c7009c00e8023002a16fa03fc07f0066167413e85d107d6098c3df41c383861c72321c03b0b3a2f64321473f8b3a1cfa2d6c6090c0e230c1e888e0809f16b4027423591aa2f9c487422d845a08d243cc0230b0209b48f1480b87ca0f9c10347ef8c26456a3f6c52b08910ed61da90fe8fcf1fbc3f3478b910a00dc43c473b91a62f9c484472f97ce233a378c6f112361cbc49046f18e521cac48b444987ce0fa45d2440f8a5a06921e8c61d07ca0f9c0658454848f0f8c1f48247205a128471e424787ca0fa41238413207e127c7234247a0ae127c72f42078c2211320d2c155243502ce06586f0809b263c0d2804d15be01e48a3915b1e7618ec5898735157a0794059901b146102ce4c7804d15be01e452a8247228e425c79d8b13242e02cc1b990b706fe081c14683d11ae1081e6748eae816706944c7804d15be1fb402b8065089248645859147081602cc0df81b900ea15b42bb85b3007a00fc8d3809d0f16081c1a4840f20460a2449a89871016262a103c207149228fc39d8a42840f0a1c103894385a2251a49ac2d11295081e168820712851e2e39c91428e77081c6438399032a27e2224c449034a406c4c78a55212e013456f83cf0fda2bb47a7871d0e6a091c92e8b1307ca0a1c144828b0e762ecc1e08dbe8e770d2485b821706fe00fc18b878a8893263c84b8a550e76013456f898f079e1fb484b8aed1e9e1c7439a8f3b162616dc22481a5048e295485b92970f02485c1bf82ed0c6e04144cb82871269265e5248997148d) (ReplayFast.packedGroup 6 0xf9c8bb85590f721ec4289875b0fba1e4c3de88df00ca0f9c0fa844120c6169c15280810fae1d24058804e81730a841cc83e703f207d447e88d10e4e21f441689070f721f741fd9062816b0a841cc83e7014e23f439385490c163c4c41687b90f621ecc3ee8793106211042d380b911b611240af88b70d2a244414288150d8613dc05a40b9a53619dc48c40a785420e64677402587ce0b1415c885e804302e443781731132074c150839907ce008400980a711720aec04c80e10eb21edc01283d31ada0c5c6a940b982e61e5c0fb80210026029c05c8dcf115902e639c82a107ce07e40fb85e70d9e1b942b081cf036a0e5c45688df10ca224c46b80b901321bd23dfc2bf11411e5e0b985870aea19ac0fc802510a505ce0fb8de3115a0ae40b98583004210dc15083e7077a338446f88d70f2e23a202fc05f1a8d1bce37981968f5f1d4c0cb45df8126178c1364439a58210e42ef86ec8f4f10ac89447a19d960c3c74f478b819200a233cc46125f912ce0428678806f438c01b4047808e040425981228b5f16bc896437b86c20dea003c00714cd1dae0038a368ecf001c90e413f800e04fa0acc00702b10bee00382fa8057001c015475d800e447a3abc00723d91d4e00391ea8cab001c32a4745800e2b3a39dc00723e1018e00380628e5f001c54b472b800e32c2392c0071a891c86003928a8e2f001c9434703800e435237bc0072219085e00382168de7001c90046f1800e4552360c00722791af600388488d5b001c87646a9800e439a098c0070261180e00386028ce3001c3384029800e00a22c4c0070b111a3634682731b211a3674182771af117be3469088886b17bc21a8dd32335025676b80948d371ad42b1469985120a2c6e2468d85120a2c6eb46698d523a22321c1f50492088c82141c386e220e415e41c18382070a1c5c4970c85089e1cc838a844b089411346398e521f0a319c03b1719151605b898c88fb11f42a246059c4a0a82177c58705dd0d5e0ab83568ba3331437b45bf8c261f6a2ddc4bb257113460f184d08b5b077c8b545859c820f9a2c0c0871d4100060008c268af3001c14f83e722a115ce2c88bf886a30d4444845579a2e1d0a2a6c72d105d15162bc90ea8a87392c3ec453f86d24c02177c67d05dd14f62d887168a470d6c797444383aa110a287c355253108ce0898e6d1d1608cc667450183ee0cae7c28e9285430f9c0fb82a106561404456450d87ce0b1457483e68a030ae48eb42a1915a07e40fb82a1227e0e7446b44ff81821e0227ccd8704f635b2223c01b03ea004c6194025804a004c08e432b83f207dc150913f11ad0ae615c83e685430a841f381f70572150476041b38736111a05ac7b10f261ee405a81df223a0cac0d9444786961daa150c1f903ee22ec150844707660e3c0a9888e8543161c2ba866b05420f9c0fa81f709fd0a8627c83e703f207d40fb9077061a39f41508e7089ff3e0c78182a11e6913e61f381f903ea07dc7908f5305423bf21bbcf5706ee3c6a245d17f077d11be7528eb50602379a224c1f903ee380a223c3a11155103e43e84ea80d301a4035885887d306e465d43e791820cbe379929703ea07dc84287130f9a009400d80210026219447888cd11ea0cbc2df43e58b0615d42fe81f71bc635fa1f1c95b1d910f5613982891b150f463b387b307a50ee680b8ec5061a3f021d3c6a10dd505ce2a08d7e82bf057c0b943a38e5a038a1cfc00701820f3409c8683155e154454b808501dd0d8e0f38537032d005600a928286af0bac1cb432d899e07b2174c393071e178462142e38c2616ea131c46912a9091e8c98634847f010403a4235a0ee3e0a0d5c48b229906a66dd900f02ce38ba0b9c1f903ee1ab41cb417182721a0c255414d829a347420d9002829b10542098d22828314345698930823f1ccc0d54113844e08fa013cca10ea5008e38786ea803b10847a04015a13e1ef2003c00700462252003c14111b2009c0038263002a058c08f814d03ba23dc395801d07c60f941f383e9006e239429e81130a3e396c71e84e9093a2f9c1dc88ce829b00744774023846a050446c905b003a001c2c2802707ca0fa40b8401d804e007401180150b7e0f941f4814d17ce08d40a088f7000e15cc46c88e5048e233c0b9835b112a1cb43f888ae82e71a8c39b83bd0a7205cc82d414d846a46440d482e311c2225400388e5004e007401180150b7e047c089814c85c706a41f283e710162854479886711ee0fa42de8467209506a600381a911c9091e0a083e707d2236401b88ea846b0cb42c28573000e19a447b83e307ca23ec32d8424835341f40a083e707d200dc46c417182e20bda0d2c67706ae1a320b9d23b0dd505c65f384e482bb1c34375414986ce0ba20a0c8f702921c8434c85850ae6001c0b8866907ca0fa40b98141081e2394475865b0a8a145c0d28be711ce19d4237815d0ff21ebc2ae884505c6205c35e88f30c0a179c3194141828222520b9c00711ee0524472817311dd069647b81490352233a0b9c69903c61c920a0c1630b0a15cc00381710cd223dc01383e3002a0fa40a0853f029223ac472811f211d05260b888fa828305c40a0869911f505060d2817111ee0f941f383e9046a0504339870d0e26143c28381bf0a22052422a8ed702e605c447b800711f6239447088f30e42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22567ee83231c3d224e04382a1007a015486980af01ce1d5c38e907b109a18f243bc287051236f44368275090217645398dbb0c02168420e8db890db12042ec827510ee02fc448886d0902209413a8877017e0a1c44985ff112a1834078825b224a079415c8bdd17d522560438825079e0a8407387450ce21e54081912491271f4c654805520a1224681c82b2908b211480a487789020a1c43687d310ee32a2447c2b905ed21b624085d905120a1c4368287051236f420e8dba910f1b4c3b2486d854a36e2240c28704e621b21eac045015509e6169931e84eb0ea41ea8481203a3b2413c8e7d188615bc13a916922363af213ac3d5090240744438275051e3a1c62185772156177c778887709fe3b9c82084171db9221e1ea8481203a3b2413c8e7d188615dc85585df1d8e221c27f8ec32082223620b8ebe910f0f54240901d1d9209e443b8e7c90eb095c52f486f84ea0a3c743448190ea491424083d50fa6221c4378275083a3a12437c875248a12041ea87d310de221a444c56d0aee271a43ac87507aa220444483d5051a35e420e802d1ae9222e26b840891130f54761841d005a3af243ac3d510ea49143e98481110e107476382751d09221e75e82751cfd21d61ea888110ea22141468d790846327a442cec308463352440cec7051a35f243ac3d5110209d414688751ad522061ea8ec310d7107420b8ebd03fa3afa1eac3d505160a1c440886b0bbe49148558c432026406427f85770846105c6929041201521ae1ea828b04e60a1c4358f3291030f5413982870b5218dc922886a87ab0a1c1448dbd1b760f54076828b050e0a246df841d1b7216841fa8c11097a37041918d5887ab0a1c1ea828b051236fc9218423217e329243fc7d5044121e619892c490ef00f486942e9807a01541744875a17e490a438c31b1d950ba662180870aee0ba4134486f883a3b1a436c3d510d73cc43e98f2d083a1202434c7a70441219e36180aa85d30a84014822102ae0bac17446bb81fe00a2334c6b50d763e0a31fc63f0cd1219618b831b1d3504be4d689ab136204bc4da48639d36421c7db48619e223bcc7d0485f9af6498c74a485d82b2142a42dce931b460a4c7bc48598376072c077445788c6115a397c08f0e5d2136081813a90930c5c18d8ee888af115c579463f864621322f8c8b524e63dba2e3c2890be113c62b485c708ee13c421d45f181b200cc31f85f08d8b040c0e645f1806617c2346c3231c090cae362832a84fb46a404b868d1d2609f478d4845864638ba41ec64f05ed20b6416883d1b9209f47a1483d84fe0a5c6c745279352461c2934835863a0c7c707482f905e0c5c17f8e18905f38841858fba905b35dc76e82851d0120660778ed7021a1c5a409c15b02ae00a2405c69524b1201657f903b1a091fe631b802d8fa6168401647f79e4e341a3f8c46323811fb6232811e8fcf385c1c847d9a5d6436489947d783ca18f23d0c7e70f4237823e6c11506be1ccc1d588608b3b09940ad91c9056107c62ce81f08af315e415a405d80ba01640e647c3837e43bc840861508a51efe01f85588f7b1ef43df8e5d094638ea3dfc497093238fa3decdef1cc51eae04781cc827b07541af813c8f33189c551454981ce03942a481cc88571c4c2d984ff0815017e215805e8b5f10ac2d746f388561bca3cbc42b23491e562158a6c8ed710ac53e475988562b5a3a4c42b16091c76215876a8abf10ac2af47038856480a345c42b0d1503de21580f68deb10ac66146c38856253a326c42b0c991a7e2158cf2824b10ac09246958856334204ec42b0139193e215864e8c9310ac924463d88564952305c42b0e05042621581088b4f10ac87b458788561a7a2acc42b0c7903f621580fc888710ac38e41cd88560732125c349049634a47df43d183aa0eac1e884428a9310ac0ba863c8a1b10ac02f840a89ef11a45314447801a4852220c27f1721109e01f811c86f7078c33a837a87f725ec289897287cb0ea467742c5858a2cf4598851b14490b161628a2b0a26288a162c5150a422cda15dd0e515410ae62bf85710bf90a962d085fc8547003461d425f8922192434e86ea83c30fc41f7800d2179074e05b860b058a0a8a0b9c50f025607fc4c8853e82bf14ac94640699cea3c1410e404f84aa01e200dc44720b2006c1f3829f00d21efc0274069888e01a445140e18e0a1cd430240b98646384205ac1f9014f3d5c7d1830d1d2502066b68d99061a36aa027c1f9010100867b88e8b061a3d4200dc01b014e143200dc021009e006c150839907ce07dc22380b50dc2190c452885d0e623c4c04b889e816b161c2ba866a8037161c00d85750afa004c05a866f09c612ec20680731a0d02d6010804f11e2219423488ec814f0084027c6110542161c2ba91030fc219aa010c021009e2192040cccf245633fa027c45b11bd008601088ad0c420f92012ce0f1bf20c346ed40218102013c012802111da224c0f082a107320f9c05a80a70576026407087590f6e45da05ac2a107320f9c28a82c50ab1029e455815f1165020602780250042216c435886302be21a428a885f05420e6415c8558809f00941508375077d0096012802105420e640278cef10d5013e15083e7009e029c48e88fd077a236c45b825f0f32169c213879519c21eac8cc8910809f02d405c82a10732) (ReplayFast.packedGroup 6 0xb4a024c0f905960514885917921f2012430b85fd085503e61659085085644c479d888d0fa603e4144827710de150c20d8ccc88570b2c215472f8bea1cd42fb86cf05170a2c22146a7879e0abc15880590cf909d600b82748d333a7475d42cb8c5218dc1658a730c53051489d42d197ba458a165c2cb028a00dc43683c9078209942ff87d5043e0dfc0a286290bfe184c8ad814512861a643a682d1128a0dec529421f853e0f9c1e780bf03ca451c0e6805d043e04c405288068d330b444938a53114e24fa33ec7a7043d18a6168894c8a8735dc13b8e80894b12943de42678f7a12a489a40f981f209cc4379305193d05160a28267210a08341088543189244dc02c9173130a424415e4543828a099c53a9084884b1754353858884cf0514539826684eb003413a43838a9e19fc2c44267806e0f041bf8a79028a184c13385f304aa0714240863a84cf00dc1e083850706099c1e4854314f20514108820d041e31244c288930c5218041068a790422312410789851126167c53c820f130a01cc01f8363008213b46b4804b028a184c40d8f3b084918a6309915b09dd180e2bf826e884b18ec39c8d3b084a38e41918ee48a8702fc0a28037079229e40f280710782099c13286030fde13b2240c7070e790d3e1c283c0859f042489142a58b5e102a145c6810cfa16220a2c2a509020d3c15284811e8a0a2c0b7814504a20acc063807300820b3c20e8f10890305bc0a2828b0901051612b820d03fe0514145c54314f20a941458699069f095410688b51e8a3c44314834e8d3309444b3804925410a2e53c80e70a8601bc03880bf054a0a7c1f383cf02de259c8bc8d6f04220834624860b0ce21a64848872f0eae4a4452a828b13de105c498428b9fd20a2c759472f82de35bc8bc80e7017e00dc1e483bf201a099c362c60309d91a6639786c4859f1a64167454394f20a940b789670422083462485431127424445a454382de259c1068a79042231248bc806f017e0a7c1f383cf01ce021c2a1875714aa4244673454382de45e40438a7909b701c4057442ba2623cec45843298d0e0a2c19442d384fa0b4c13982891b2610746c642d38a8621ba152c89304aa08340ff82a5028b26541698144854b0a9401b889302de45e4436825514f2083c10685ff0d9e1b6c3729091079e110c8bc8ce714aa10ac26d81210095224e53c903114f209440b782af006e22141bf83850566031c4b383cf00e600fc2ff86db0dc2110c1b78aed028122368988f3b0d0e09cc00e488592d60aba440c5d90b1121de00f813a90df3a1413b8d7c909b3aec1398f2a85a700dc1cc82d105a621da301c29f07ce0f3c137860310991926324818302ee224a436c383011e2eca426c38303991d7636786db08851d160dd81cb01e11a7644489c72082175c496458b8b1640cc8088413200d1056150874507290ca619491d31a5e104c69b401d977a105400e8cf4882b104c20a8cf88c37180434e858888ff11fc6da45058a0a348c30d8d208a0b1414804841920211416282861b882e108c68f414d829a21b47ff45058836401a21fc78107c73cec66340d39b7603640698d20851f1cd4146c16f0c6905161698144850f0b4467e4037851a14141f18087109a00f401b80aa84eb00643ae403784ea221490c884d10de0a1c05f82b3207600dc4468ec6806f0a1c282888504ea02fc1598049228e186c14683e3010e28b44268471219a48643878037207621bc14788811dba10fc7704885851a213402a8985051a2134073884d00aa14141f18275054e0a3401e886f010e0a1c1e782a111360a3c763841d082e3af44428ebe9137015401e83cf1de2107420b8ed31dba221652a8f3b0d5a37d440d486f8a0a0a1c761828f1dcd213628282870bc60a3c4428ec68bc7339477384231de1141614682750bc621349848504909b451c4264795837e06e40cc45e3851a09d428285e30c2635bc84c917301ce22622f1c505051a09d44d38d6f213235bc01e875d079e039c8bc88250f2a055c08191250bfd141614687d3050e0f1e1e3850519ae108c7684505883a107c671443b831205f40e640378bc610ec01b85050bc6445401b895307250f8e143886f07c5224615283d4909b02fc5198890854b28cc1524217817e0f3c052815320b618f410b805d0c06213244cc6131ade00f43ae83cf104a1e540ab810324a20e4a440c2cb14c921ae4248de6806f021c2f19115006e10ea240cd6f21310a36143828d075235ca146c287110221ac076901d051a3b0c20e8480912f015c79d8b0a90d70a1c435828d1afa35e420e8417084635d46bb81fd193d197e32f897890d70a1c7638ec310d62212240d0311d7911c638782a1007a039c03787450caa0e4a143c275112e29a4143848105160a246df90192026105c211900b08e2349244bc28709020a2c80c82731e660a246df808704ea0f3c15382a9112e226480280450542404c20b84232016349403085b725763cec07386ad1bea1e0244cc41d2025225e1458287090240641448dbf2026108c5a88d24912704ec0e648778a1e25a2436d0090842347a240c48110ee209413a886d0c261764539863b0e0e1c1444991470be606fc0e283930c02434c2b8803d04ae2ea42ed82f6912721b413a86130c7629cc2408877104a176414383cf054e18042d088931951)) (q (ReplayFast.packedGroup 6 0x3848b3925d248516160e1801d0c6e0a4c2ec86010b423dcc2c2801d0a1310747bf40eb83d203aa1cec1590a110e461ce83af1435055e1ca8157107a0e4240cc3cd026200a40e68107068d1a1e0ac8b1c8cff201c40c424b849649e20e1c7f9038516e61b992788387070c00e8d04870f0a941c38846871719fc2dc430f9ec23d947b58f511ed20e2c745421f9f4638141878f5683871a1c0e188070c2603847c9871324ba231c45341c38c6e18ec39a87d5100e3b5c4c080e124ba070c2ed9195043e0f220e1c63701c2070c895914724851a1e07386370fa60384343803d012e497482880af0b4e06343e348af9d1e3e441868f5491570f2c0e648a78bb6070a452c0430249228667d88a10846107c7f148a39e4a3abc13f8fda9143345420e8d18913f0ccc09d489d84fe0a5c6c9417182e213b2449c7fb1125226e6a0889b208a108c69b489b882e10646a44899803a3e1213dcf2904f63f6a449d25d0262176a23ec3c91f01104600e847c85cb1044172488b8bc2110a437cf5f1d160a547b7486d8b464282435cd7d050a3a12423c05f11160732362c4211a1d0a66423829888fb11f47c742ed803a33c2070c3a90c6e0bb412b86c501c20074746886d00c200740ff81f305423cec308892d233a11cc7a785d703ca00dc30080af0b3e010c435486d9efe340c20d8f7490b70074426cf791a06107c7b946c581da0bb6070801d05da18dc3e986c504a2451c9228f1d10b6213427c485b9ef210747b9484d883a3c6413d8e8e8ab703940738ef5125a4aec2ad91708d8b0bb431b87d301ca039c038806f01c20a8400e825503fe07cc17486c50e3a45c4496886c8d8b45cc0ff81f30c6e3d3c42642e991320ba227cc01d1d2609ec78d42ed81c20a8410e8ed7052613e47a786c504a2451c2ef91c3125a0e4c176888d003a1fe43ea904115fd1b16070829309f2007412a820d0bbe24b44374585803a216a27cc36f0b090a4e00e86c509f20a4c1408e7889f3007427c48779d1a21ae7c183231bf91616070858490832f9443546c5803a492a2c2d091095700747af8d9b05263a2a242c5f50bee1aa4145421d803a21047468d9d052e3e0207cc6cf0baa1802070c0f901c208748b9825b04ae07d40ff81f30c1a278431b8f4f101612ac39a86e10dca17dc446863b0f224a3c19883970e4a0efc05180a5090a00a2255c1ff03e6202c3ea82210662386a23ec01d1e0d0d0e17583c081f301c407092db043a03e431b80e501ce01bc144928f068618ec3858584868718dc144928f01ca039c38c8a93039903e607280e700e201bc101825503fe07cc7a7863722e64b6c0e683430e6a1f54110833d01f10d0e0ff81f31e9e18dc8b987910e3a0cf49734289832631b20ebc01d03ad038607686c5003a038439c928f157e18ec81a880481c303843088abd0c76079414440e190ee0944403836f08fa07e4070834288fb21dc10e86c506de201c435807100de13b4277868308fa22341e484ab0e39223639a85f7005521de12a821d22e61b144358f4f0406051400e886f8ff221b20a2c07100de3bd430880c1258a051438e83c890db3cec57f486b803a304c9268baa8f2307fc0f9822113ca21a2362c21d1afd120600e8f151ede0a146cd421d8732007412e86370bce087404b9245053a1fbc3c887b709021b141a480bf0732007407881cf07a51b1610e8637248a1fbc12d8481a48a02fc04385d900e2039c362421d81da18dc10e85d904a2451c560880706de12041a1c97f068d087612d821d017e29cc07781e507910876037863704aa1764560821d17ca201c1a1884d8442292c434434393020d0a2dfc0bf0b7e0dba424ccaf163d1d5e5ae836e81fb039c07e474d90d6212418c8e588e7b023c96647298d060dba34fc08f04dd1a460c682d08d0f3134306467b8e521a4207ec0e501fa19c2314c7590bf912ce02184b28a87310c19543298552094a024c4ed038e424200ec01d00922b9a143c03d217e02aa0a2c057006f1cd41948442803b0124143816f003a01bc0a280370a8618dc07380e50c761c2c39c85858e6a13b41e4855b814615043ab454382de051477d85430c6e05122a1c0370792007403881450a86079455e87070e72201c07784ab89de07942a087d50e2e4104255814e8a8705140b7863a8857028c3ab421d8bc208721eec59f0bca17ea1e2c6c3015d03e61e681bd038a201c38e924501f10e1600b8876865316bc206867b0de108761c2826a803b012400e828681f30e5c1e2401d828a18dc07681450652079401b817b0e8a278440580f101f2029402492450b0a222438b821d04920f742fb916900390f767a78049006e0f04528839706ae293c1b68c751346197442640f9806e0ca40bd80a50092491405181e5028a095c12d81f503fe07cc02e802903fe07cc02480371e9e222434f80f906ae0f021e3c3c70c750ca60a283290c6d0f1e70a855a865300dc0a283c90bee17d44e342d3854a279420542cb8376072c07442898e6a0f2213cca1d133e27a213bc2eb0e2d09ce3b2866f0ada1a1200ec01d00920f1c79382730aee310c51a423f83ca065a0a2c04904f103e607c8036803b0124343832904e6491400e40f98d9e1b6c0ff81f3067205bc221407587ba06e469385770d3d01260a280490c520b2c8b9861304ea01d401e823f009a) (ReplayFast.packedGroup 6 0x16fe0db81948b3b17bc4314007865e001a17dc2a105f5161e00e8f088b0b0ea43d34075854e01d2220c5970881069639681a48a0300742804573a52e1d9a1c3c731070d156e22c87628a9f00747604547803a452229cc32f0d790a7600e829c8537007414d42df803a0b7a061c0c30b39057e39b815e8a1f007431944a583fe1612225c3230ae50f1e2a390c0874b00b47514291852e0a421c3c5c120c90e0e6fd8e8b06463dc21b3c31d063e38a21accf5f1d160c746fd42f185e20e4a1a8c0cd03990d367478f8f052e367a177c01d1bb6383414b8d5285c70d9c80d42719f223a3c1918dfe802b119400a4267863e0c24753409580521c5c04a423b8e9a4a4a11cc49b094a40ba117c35515e9051608381cc82170f2c02b838681c33db420e8f6081bf0bcc6aa82f48163023c1384069a26a099c8a287bc805b0384100810b0476080c058802d0e6a038431d86371302223406f8d2b04b601c44d7806905de4a3c44185390ffa281c6fd40b1805a0514058421b8bee1cd437886a90a9d051639a810b14e618ec30782e304a902c601680b101c226845238a3901c2076c39687350c76037c1ec83510f6904164fc87cd148101a631d80df0c220d32016c02d228e02c4070806925c6083480d4069805a451c05880e100d2083451e4069805a451c08587f900d23cec6734069805a1fbc27684ef1e9e451c8b980e1125a3bd402590971ad226bc1d2822e805b01a4085825b00d204140f48739047200b2082c0e1020a05140708361137908064d7814586d22a92082c06906b201c403287f90436084c31b8f4f03fe07cc0fa810b01c204147b383c70e3e339c79d82010d3a05140f2859f16050416034835900e2019431b8c470436084c10a8f4f03fe07cc0fa810b01c23b34060892d0c22051438e81050c761c7c58140698c6e0d641c180ed0faa01a21c1c63706b21f548ca421b86b2042c10d825b06b2086c31b806f10fd086e31b87d504350d6631b810b04aa179c05880e1134229241ac8a4685c7088402a825a839f0e0c221410b821603840e7825101da18dc3e982e30e6a18ec06f83978c222012171c10b039e094417181e90e72467401642e3839e16fc08581cf0c6e179c12880ed1e9e1834070924520f20e5c17141cf816203842878a430896292439a810b03fe07cc31d8a731f26073a287c1e90e72143c016444b81c202c44d08349190e27e40f2850f147e0eb497642e3935e112c0ed82e288972a940ee90b508962a9a2a0c10f0c7d073e39a80ed0c1a27847a7863b0c22202c15287f9198d042e08580e10162095c51e410b8216073c0f481e50c6e179c2a087350bee17d431d89c70c221fe4402454180ca0d2407082e30a8226ba171cac505c62b1a2a0c8a7141e0b8c58d410b86de0f3431b898102161cd42c385f70c76271c307861106e601bc038840b21422bfa1acc1db05c70eb4225410b86de0d241b9806f00e208e408587390059042e31b87d508161fe4623923513023d3c0708ecd135e0b8c453810a85c72b145ac8ac682171504032914701c23fac8dc810f025204b41a382e301761c5c921835702160f045f3837107362a42171c3cd01de1c741e2423984722af211dc0b101c228f211cc63700e201bc308863b203e1c2c3ea855a845f2b1454288b102e508960898e8b19a608bc73741138226089411d823919d5080679d85b7157a156c31b40b185c60d6439a8201079a088c4f086610e26183c30980b103d2057c4418e751e4e13ac32383468163088c17180ed06b2198407080df0c26183c39a90bb00d202c2171c20104460b8c01e86610e26184c7c986428cc33bec1ac42e3844608041ac8735100e0b8c31d464386e6213a171c37305c516e605180a500510dc64228ec286b3088c1ac80e106ce16e21acc6370faa03841b382230c6e3d3c100925d06b208b48ca87fb22e628cc020803f007a09bc76b8393066231d41b8804d19cd08b6111837304590d6610089810c86088c449803d100e176c8ca80bf06b10e965538c8714050dc683a8f5f10ca37f21acc3c90fae0f021a9cac513722a14563866114ed02c676680b0857f04dc215420184460dc41008735044629cc15f434d9d9a3d9a100c22306e208043f78739057f0e94116420184460dc41a680e106a608041ac82bf044622248a342bf857e088c45d435984020d344ce80e1114e0d4c1ac83d8911349e4444912a9177294453d893513f908061a680e111620802016c0e10c6e18ec06f802c869b0384111837111761fbc39c83a514de0d3453f48bb8446079428780e1114e0d4c76688bb057e22fc31b87d5117922fe53b8a6b135601ac96b48bd83ca45cc05f91470ca2332c31e8bb291770d4c4d7811f03b62a14563806b025646ba016c02d1009143e55e8ef5162646721a9c36506a626b2100c0e113722b14542850f03fe08048a38a7686b31ed43af89af06b229fa45ac11f158922ce38786ec91633ce456348a78e5a1c9c566485b882e34e23d3c3ad07562842392ccef1541122e24583c88c0313b43418e6a89cb1a0c272436786ce0d944de458583e61e9a174c87d20be2f9a0e1c4ad0e4903861d480e10c6e1f4c17481c310b50ba61d480e10c6e1f4c17481c3003a3de47b9841d1e390ba607080e7038618dc92282e9228d038607683a90386161439a82930c6e))) (q (q (ReplayFast.packedGroup 6 0x1c72242c735090911c607284708a93010c2a44439811210e2446c88d0c6d21c618a8bfd1f790a0600e82811ef121be517893912ba1184554448f8962123a140cda305023c6a3b5c3fd02d605a46ab419b8ea6066a0a8c8c302a22b92378c11b023200a21dbc01d076e3e0a0d4c1a90de10ff670f8fd702ce36ba17dc1e705f50e461c883fc89f3462455143a78bb22d9c8e1435386a622521bbc95d05ba2b0a17ac4f91ef1041e17b82f5020e44621b3c7370a560e9a155c2ab1a4d02363b5808d0b55071e10681c686430ddc7bc43158642241c18a88711bc10c5618a83131bd90c8643783671d760c846ef47158e0e1c52441c88315fa0c5418c8ec292131d24090488395fa220c75a4425884a0e5211dd06d0475241e18b8311063238da180c30113fd240e08182f287d311341f4844e920338c47628323202d23fe17a88fd879a0cd43ac48fb8f02113c30c840c91ef0c8c66748e19a5a045a0d4c8e1035112867d28e0909423ec2207c40f06dd23d62588f4a91e7060c0bb85a691df004498148ed866a0e0422143cb87960bca475cd2d10a5135e26b84ec91d33cec473c25706e5239639b928c89274b148988492818f281406380cb081114e68468fac892714e479d856d18e50356271849281a7034c06a48e182d205ac6af48df9ef23e8c18f8e928c570924198862b0049237603d822691b73e247c884991f1502ce898804b0165235646a908a91b341e411348d58936431a469c17910ad0c1e18386951d111d963b2866e91a32b541638b38919f0ce41b7448f899e123a1a8c05d066e0d4229cd1311e7614e486582ac80ff3a4c7c38da31e3601fc7cc48cda0da214a465c1bf03720652464ccdd1d263e7c1218d08918b3a547d682431a1507061998335071a07040e648179a5a1f623c5c609102d0316062878a80b3016422947d9822e17340c2440388a603142d540238e12008a0aec70702b90e2e201838a830b1f645384179830a05e40e648c3801e30323fec6a90dd516ce90f90930ca6494a1c6c1cd071a2192246c131068d0ee60ce91170b99099e13383b88467123423685b282af055c17a846d0f2d055e1ca8157037e11b411947d98fb22a22133c2671dde0c147e747158e1a1c4c38a81ce8ed7175c58e43718ffa0bda1a5c5af0b110c6e7628de102ce35ca08bc371022e3ba41908de683130604433417d831205f43b5430386c20d2c57c430186020c6c1818e12860338dc1808fc491831aa437448bf83de309420f8b8a81a7034c06c80db194903566ce8f7901aa340a3d5c08b0f5522866e787248deb03fc37a40498092096445087390c76184466382451071132e00e84ca917b107c68048bb9b623ff435c8ff4844b3e0c7c086b51ef90126024822484a726e44de899918de26da112c225005a3f8400e84ed038e094c45d4811925225844ae881112a1222e953888b193922ee45d8a4308ca24ea45dc8a91fed023604681cc916333bc66d48a38d460efa241cea916750a0e24181c884f709ec14188a29157274483189c0914f199433385888c9b346c1918cb68b67193424645738c2615ca1a2c00d0819091679d83448467040c17b41b3947206cc51d4113846608940898244868b071c2038d5d0b660d1244ac61d01960ad2342c4430b5e1a12449cd0f199e0a5c651428385060a5473d427b84f63ae2444c1db1ba1220e18f8fd490ff02fc693486f912a3aba432c10305f1218e00e886e90b341d47af47a19ba20f643968b708e832c3c58b83e113a118f625c928c8c03056c40c4117863e284a08ac117022a266a0adc01f02b60732113c2270f4116fe36986c705150d4e025881a84eb06f42df404d80f200b413a83cf0e8209d4026905100ae30946118417185509d603c802d009a039c82885a700a6015c072803d0ff649740328275005a242c05792db0c7a05545168d850aae2bfc3e991b72522153c37782e306a6138c2b0871f0b8626bc54c8dc715490d4e17186011d9a047c1a98db690030a840c688008f7b00b45348740828b061c0bd81cc80ef01dc6ed410382060512314c6290bfd08e688585f3127901a603487bd094e08e2427c1550a6208fa0adc34702b61e1a422cdff092e381a2f7ce010bde3e5a420ca190c961ff6083810311560bd23fcc3730705170e2e18a5f0b7a298234ac31d0d291fbe6bf837f04391a561858f5287071a541c1476588da1d9201cca5f08c6297201ac16f22f21d02018c031007200d46a9469590ca376c18c8e0e8bdf0c8c748407786423a6a026cce90d2a17bc026804100ee09d60b782750e81013634a804d06e6339a3ecc309063e3a923ebc16f0e911a5667480791902216476b88070d2a1f5c608837307051f5e1b9869c8f9b0c647d14695a2421a5421346f78dee3a5a3d3c4012576186427f47679d261d8e702874d86463e8a37bce0b06463ed22a0c6df07b900962a0802485170f3414546f1a01e372c0b28e528d7b1e8c6bf4633807618ca34ecf611ece10747b640b182a602c2131caa304c62a8233ccaa5135e1f6455046619b4638140b28f788c8f3d846fd849f1ed111a658f896f08d22c8227bc8410eba0a4a22fc94908be252433c84f68c871cac229463f8dee0aca018cd9f006237fa319c0351ad918a62cf86d30c5100262b680088c1f007488245ef805a01e216bc01d05ad) (ReplayFast.packedGroup 6 0x19a435b43db8a4a2a9c56d91d7160d099e7fc8aca83e3063c37741ef9862025c85383db0d3e17ac0f78c2f061a30720f7c76d0d3e07bc853809707b6099a0f7d0a703de174404b85eb0d3e07cc28787790f8a0074021894903e2125425192a319151746111804d0ba11dbe15192268d3f1a7c1e6877310721a7c5758c4b171e10843b74773809a1a7e954902b03e5189645d8fdd1fae1ad47ed461b803a217c6d282971f5d152625e91fc892702fc4164195993a1a7c0ca448d8fde098a236c1530b660e3a226c0c7249d0aae22682ab089d10a602e83728807017412d43ff805a4244674828b041a11b21e5c2a102060be40e088132391070632781c0870b204c88c42df870a1eaa126c707066a0f2a104c6c3010e0ccc2d9417d80d6076c39885c1049a253a0a3c3cf0995036e151817d015901660f6924f00b1036620184288137175430d40039f9a3f4404d88771fa23f342498fd11f9a26c47e380030082026e2118d1280073ab40018eff1fa208ac2c88fcd188a108c6898f5d003a26ac7e9809b028e2fb470e8dad0bda03ec2a4409b9f9a3f442118d1315c6000c12a89ab1fa63d7400e8eff0ee21dd43c2877d103e08241ff8f231f9607dc049836f15da1232001c9a71fa203647e4841b1a26010402a809b000503664d380610006033c7ae8fcd01b2036c6d68d13008a01ca001c9ad1a2601347e88fcd00063f2c16f8493882e3f2216fc9ad1a2609447e88f5d136a3f4c31280551d5a08f42c8801d03ea31142db840d216e4b14249829f01260b7c3cd877317de051c6d68fbd1c3a03f46274003936a3f4c7568f5d1fa208f400e83ff082e20744108fc90f9e1dec79d8bd1087a000a4dac9ad1356344a4d8cfd1083a3f324d6cfd108463f3243bc8771fa126ae81889a79f9a3f4420e8fc69347094402648779f9a105c20e8fc903fa3f1a0e7c1cf123120d639a910a81bf26a45f380de80ef21dc41a8076833f067c221499f809a3f824ccd191132f14ec27749918dd21f824c7cfe7131b4644277498b92de119458f4907915234021a2c3ef07e215b41a248db993a236a031c36f00c60dca46dc73d032d127646d89070939261e4778d8092ff095402642bf85420afc841497d806600bc6514969844601341254961981e476c5c8495d8e7601320e0c1c106e1256e86891272451254e30e881b00960ac24a8c2dd08ce25324a7c2d906ca0f62139c66d0d9609ca4a6c1d900ce1cb41b4917b01c5252e037804c913b0134076482d809a03c237dc7b521ad09fe6a88d6504fe353a172cdcf05ca20b222bc02d0df60d5422b802d0df60d5444e89f0929307bc39f85ea928f3d8439f8e8a928b3a4c3e68f668a87150c43049438dca239226dc4db009918f631e807a916701c438b8671010e325224bc709116507c624b81f08f4b110c19a879680b34b1402c8220819b014406645238a461e946f2493f80ae489a121cf5919fe090c744493b8716086a328c6511765247e9198ac2905f0ce441746c58d8a3e3a02ec05d01d923660f48cf68bc309b413485e1220d1a462f0826c896714d4377405d8d22017416880a303ca12cc15089e10462154437891b707c70f8c12b46918d22017206ac0d509d51f2e16387f689f7289c2318a2480bb017407642c189f6428202ec7cb04ae079430689e10aa201741b79079042a102c16047cb8f96236412b485b810e47e23e5c2570c1a216c016836f0662083419c83bf09161a8c04387cb0bbe110c27f8737123e009242dca090792089a005c1e50016065220cc4190846216a20cd0470832352a49ccd4320a6106c81e49359542118c551492d801a46822b5c33106e107860f084e30ad5180e1998602925321f409c86038c060732490cb430bd22cfa160c2c11262106c5404917805a282a293c4c7099e149a35cc983122d134e0168920859f134c16746698d7219a47db46b79f5e1adc7d84927805a05bc4b389228587007401682c2924700749688aa2924300740b78ab512ce42c248fc01d08ba214a374c7090e1e1ba248ec37f1205098669382610d15246e4f68d34923316bc20648c185421694460455b94c2297c52d855b14ad1a3e2de868e806b00b401a49179ef63df47b98b891eed1d3e5508a7f0e9e280a139c2730885109615084248123024421b48a38dce228c377491599de2aca301c08f0712180c43249138e2a1382059c0c7016520be63f84428f4f4aec3d3857d027d11be417846e92230b147ce479d805a43d450540278f3a009c20d882c913b1164578486b8b7a18c23fec5ff00121ff23cecafb10d6227457d4601879a18021e9c79d07a503760d780dc860b0c146fc47db82de1f6c2d4490d841a486247bccb311ee344241ec16f0b520f3c22141239752048a34acdfd0d2a3a321e5c3cb107920ee00e883a831302b4021818886971d641a547d79b121f5c03449078946125c7d548f18572173245cc59f188e19aa340c68101ed1486290897a8247010c09144a5894a0882405ce931ef20c7470243fb87f625d224ecfa5093a3ec21a6c01d069912161e684848463202c15142098462082231fc73716c91776197863e871718641c542838a620a0a03ac1bf00e90aae2ee82aa8d7707e435d488183ee220244ac01b005a23c23fbc01b005a22e23a2c7450fed09ce3838272842f028c10b471d879a)) (q (ReplayFast.packedGroup 6 0x80c338439d803a01da062c0c5089d0e3625b923a8153467c05442f38b121aa43ac86ec837b06f40db81c502060ccc88c82f281fb07bc07e421783ca085a1c2c4931ce90dd6150838486a3076c4a7418983de062213ac71104e908e63de8238865b07bc30541058e6e0412126c7130499001e0168006860f007445842f1879a0d42154d0d70f41056e1e6815a854f0794215429189ee35fa10bc1f5042d066e150819a84f715fc47f42758ca60e32138c399060d082e2cf85be82ff00b400386ab227e17ea0a8c90d06dd04163508af681ab121c27340b1805a34ea049c4191271023e02e836a800f17fc00381e9011e124c0478007017e0f3c0bf8403192a0166043900c800f016404783cf02fe10a42ff805901da209404780bf000e05bc159808711220074058809312d2290c06a843f198e012c196852f224d035608289a08127096c02cc007003a023c02680bf02de0acc10680b1126a1d3a003c08f0162001c043889109b63412003c08f0162001c1329217122e0e441df8f78800f03b4047889d1dae17fc05f83cf000e15b42d080930c3a493c486921900b2254c95e84d51211024e44b8afe800f22740fb80ed0ce22ecc4038ed7017e176413d8007112e11fa003c6a3079e1874049875d05e2001a047c5ff0e96082c2ec826d24ba054404785df22de05fc00f80b10ae21684138825104ea2b04213836f10fa035213ac5a104161764136817f02a2470c351801f0bbe02c401183a70dd61cdc27784270a4e243c48b811684e3082c2ec826d02a205fc00f80b104e2109c18a42718b4215c42ec826d011e177c8b791c30d46007c00b8be50db62b04213897f10d242dc06ac0d509d908ae3b583fd1b6605947114151816205448ab86e5074e05fc105804d0456094418a422b8dca0f344bf83350e9205bc03b420ba48a03b20a8c5d904da007c372888f074d02c62ec81e50bfe054492280b104da470c81483bd222e12e446141518bfe2f948c88151041614ec11584e50e9108ae05f919103ca0aa449484e68417054405f85ff17ca46440f285d904561cf478781cc82a317fc05f8be503ca05fc2ec8151041608ac36786db077a240c1b58839222a2ecc46d800f002e230c25e91d90cfa1ef4187422b817e17fc0f2817f0bb207dc9308023104a085c159420b841607940fb8825042e0ef40118966841702fc5f281e50bb207dc7f2926112ba01bc0e6823f0c9213643ae836f055225fa0a8c0bf0bfe2f948c881e502fe07dc372853b0416100c038806f0e76139c0e6842b0d5a054413a420b8bfe0ae437280bf17ca082c41280a50876242c84d912484170134813418b817e17720bfc59f0e9505ce696811e82e3104420e8586827f05cc543413d83b60eac7ca813c81eb16845dd40d79c56107471940d18e4e2d0200aca6f002a2a82050c7370e921582049d2190b6e493a002c00502fe38fa019c5ff05722ea460480ac800b39640028d670fa639a40198e4f1cce188c1538cc9008209c48fe8895082e392402b92df095a0e747318e5d09e62cca019ce67000a359c1538cc900822f848b4856d0ade15d487184171c92015c874813f0d0e1fa44774005854e33246f680411cce0014111822b0ff637c2002ce59000a393c7338ded0b22171c7074005854e332402090311cd2062c7338ded02e2399c72c8623054e33246f68297006601045f6841705221dc43bc87751c9215a42e785cb0b921df43f287510fc6207c02b8df70ac607dc04986b3005203d400283f50ada4aec95e84c91cba11e428b8474800b15a42b28495095a3974278847508ee10f4264851b0a2613d423581ed0142034406b8df1000a0f1c105427184e23324153c77f1ccd09c60bf8e3f206218da0bfc17f1cb1062e76f8e6282ff10747334171847a383a046c223009901fe0bf807f04a2070c016816f06de18ec39c81710faa410490c84ca80ff05fc81882510c4a26040e1802d072e2bfc39c893f00ae0dbc4c288ef217e135c5579031096e2bfc24a8c470faa0be482083752432490c03b82710dee0f240c5841d0a62023403f417f838605fc6368585096a32a20bfc4b50a62070c3128f4f005a331c682816f0c7605fc1cc852520f6494c0258257087e0a9c43c417f998e1f548748ca9031605fc046850d1036132a312c70b0c4919a64bc892b07c225c20e1c55f0bee4a8412b825b2142003439a802d003618ec0158a730cca210c19881c28c4b1c6431d45eb805a006c49d45d1a17e095a2d9c6110af305bc402455f8bea17dc39a89c7072f0e5c31d450f97a60c8c641446d86de01221edc1bf0372065a13dc71509d908960ce8a02834f12fc27781a700f5082605684b9041208948c891c50bfd08961048043015612e40f790d3031a12fc11291e3004611cc69d827b05721f6213dc4b9097e008c8f187350dea0612112c209008602ac04481ef03120714869818d097e311c2ff84fd1a76089423687d8844b07bc0c482090faa43a447a4209808602ac85f8089097207bc0c481c521a606040c684bf097a08948e284fd1a7606142d98209067a0122112c4bf031a010c86981ef0312089427181391a5a16cc0c24225897e06347f3804303de06240e290d3054612e40c091e102ea157c276856104f61c1438483371d5615e42d4822507b509ee7f389f50c4a09ec5534225844a) (ReplayFast.packedGroup 6 0x341a061d2a50186268c90c880512cd030e06192a50d39030e1a48303041a0aaa001cad107ce030c10b8003018e04941a481c70605049605f812524320ab448b800710c22452092c0ed005a268c7b38f6d122e44c400385f11ede188c55a40c7805a00742698ab51566083423181412465000e1f38ad1018e085c4ce80c3005a000c092820d032a007455a8ab302822aec10fc7b9101a1fc20cac0c3018e085c092820d00ba087c79d841b08ae065210fc303103637d47f0412580ba0aaa001c3e715a2085c06380bf00de01c40738125000648644b384d3253e245c32a821e8007039c11780bf018e01c409289a304ca19c40818303000509966b791b70c3a15e210bc0c7017e325477c821704ca268c1808701112e46dc673430183d211fc33881030005099677c80bf192a259c516929f08e240341e4422f817e08344b3929f0e26126210bc0c706923be405f8c9517ba22cc9078302838f071c2734195845e33bc00e814195060d544d940c7818e079405f8141145a43f20a0c141018e079405f820f21fa0a9c1e0919109cd050606381e5017e03a40a08967055a185c0ca4141818e030c0f280bf041a11e407490db13460c02063c40303ca10b40f280bf01d2099410b8071041e19c41768103018e0502194c01d0705099603883f0842f079405f82ad09a6085c1bf80e90049085e05f82ad04ca259c387815303ca0e4c081867100ba0ca2061c3990186128427a40c39306129c1cc80c3042e13d61d483ad1571085e0f280bf042e416c81081030ce1129e1d583a91405128605f8967055a001c37442ab817e259c15582ac893301bc0388818845f08bc4f340e9870a00fc02180e8880f102420380190f0e4a12142c4a1094e381c24c800484ff05bc15885a884b309fc14282971bb102e6108825880071a6405c80050616000a05cc30d0171106e6808f6d08363d8a253c4a10936129c7d544f392622a0420b8852828f24dc50f8461144d023e0a3808e837b051c0de42f3828e0bca1e5c147079513c60a38ece824b051c09242df828e0b7a201c147080510a60a384288143051c05044e5828e17aa26dc14711e5036e0a380da84e7051c139419f828e067a0e7c147039d0afe0a382be80bb051c02e44d7828e1e92265c147123113260a386028383051c0e04261828e098225bc1470ec9121e0a3891c859f051c167447f828e2292119c147046511e60a3890288ef051c3eb4475828e23b21a5c147069511ae0a3872e889f051c4694157828e055a0bcc14702f1110e0a38684887f051c4324103828e040a153c147054d05160a381448877051c314421b828e086a215c1470eb9109e0a38846878b051c1e242d3828e0b4a01bc147006d0a960a382a48833051c4434231828e08c21fec1470f7d017e0a3805e87eb051c2d743df828e1bca1e7c1470f2d0f360a38758870b051c3814379828e1a2a1b6c1470fd10d1e0a386c28627051c2a84309828e193a084c14702110bf60a385a685db051c35642d7828e1562165c147088507360a381cc855f04ac4cf42958632001212cd18d0bb907760ed8788816302c450541d981fa01320e8c50304dd06ee0ee81d1144904ae095836f02de096414a820d056607140ec834705c20abc12e81b90256249c0dd801d135e076c552834905962a9c1d6929d0f6a1ec43cf87a907be0de40878111151a280c86282eb06fe456401e857285970abc39a809d12d6433a0ecc12b052a09641068927003a255455289af121a2a641a4868317062a72095c01d135e05bc14a8259154a04ac0dd8aa312ce07fc106812714fd04ae00e829504b204ac4ab8a7e825700744d7812b154a19dc1b4872d005a25540ec80670a4614fc18485c4855700b430e8c7f04a90a6e233845912d90a56307802d05ad04560b18111022a274a145c39f233d096612c892284d3179c31b4259805a132a096c12d0e661f22112c21d035608920fac1f505160db2124c63720d9091e0a3886683e7493c2ef82aa839738cc71781cb084632e20e5c1f31c56072c717841703fa38b20f9ce33083a38ba0e5c1cb1c5d07be3118a44839737f401680d71c6a00743cc41bb803a13e206bce3301ae40c465c84231c5d035e06b8e2e821b0c4417e83131bb9037603387610eb603748a040758a361a5c3d98831222501b60ec91392281016e0dd887f0aee02fc00e80bd01ca02ec0dc81bf012e01b402d8e931d323a5c311810d13d6072c1c28b9500e9072e072802d10e9043605d80bf017a01b412e801d018200b41cc81cb0536095c3c68a4d1ce6299202dc1bb10fe15bc2bb80bf017609a40fb801d01ca03040e281b9037e1d14833805b008a226c38b84bd095a0a54086837f0a09072e0a3887f0aee02fc05d8691018206e4016838500ea096c201882f0dae1792036c22300da09220ddc0e505da0cac2118586828f09640e581bb03e6091c0a380ef03de1c6496482cb122e1e0423990c322d10b2e0f982590976143c5fd424784b21c2c0dd92ca828f051c1e641f3879a09641e7824703e60adc02691b7059507ce12c81f303fe47f412b424784b21c643858246879b0fd4853825983e64aa40ff897f117e0f3495481f303fe25fc0f981ff079e096402482cb056d0f3604b83cc87eb2f0c1fa8c05185e0c8c5f443f5983a0c2c5f443cd83de1f1a1e3c0bb009a)))) (q (q (q (ReplayFast.packedGroup 6 0x4644848906d1ecd044e06581770226050c065817702261cd40bc8021016a006c8c881c3110a084410d84e882f31a8c62a41778196020c010920d041a27340ae83bd1109044e0418021016a46440898399077a424490b906d1ece007440882dd123d044e04180b52322424442c801d04c6220a065ca730226206c0658083016a46448368882822714cc65a91310869032e36e86e503220ef404180b52322433c90b823a810702d48c88113030a0ef40bc8177242e020c36e86d120da06540b784d710a5020e0bb8185077a485c06581790106044c01080b5232232640e38197037e0b34158820d090e23320e3c1b9258e0aca0cac1130ecd05de05a8179030a16a406583bd0106044c8c8876704c61af483640cb82f206141de8113016a464406586cf0db61c4c0bb40cb82f2061436780b50db620f40ca4083822602d40bc8185077a064c0e38083019626a40fa820f12b246dc034420f87aa131a0fac185077a032c4d481c7032605e408980b5232207d42bd89a9050a11a43b341f581060f52065c113004a071c0bc8113016a464400e85a9019621bc42941c7830a46445498144830b05e408980b5232223820bbc4d711d502760bb80210386481405a8ba90e6a05743ca8023229610e412f809d111611dc89b883b0d7105e605a87350226464431d816f0c2234ec3b341778e6a264497c863482431a347494113816a044c090919102ee2f04377417789b6489a090c113131e464405a8021022604841de819119321f840c1825706de29e419b83791afe04ba089c021016a044c0bc818302ee07340c2875682f302d4010817904ae24fc8c888ef06de23d46c0418580a6489a0bcc021022602d400d919120f20dbc82d8337042a05e401184850572205a089c3f70abe464405a8d2d038a062408981910d9a1b6446f883d030a03fc1264113816a41fc095819480430dcc10781f5038e0dcc0108113077a06340c18177085608bc0e684d9042e2ecc4b5833f05bd08be08983bd038e07d40c68373042e08660458bb282270dcc0e380b5043207140c481128433071c05a821900860604104838484330dcc089cce9095500868c88021132e008a010c1f506e6071c05a9191077a06340108113042f33a415e4113809a174c389801d0cae3fb48d392190226117c4a24021803a487c41c802083eb0dcc0fa820f85c6071c8c882af097a13ba0fdc12b061d07d60e3812119d217c20f8ce091d2a0c8c7d841c7838e0ef405a801b0ff2442c49e816f106a0a34367846b0856221435385b50ca1071e1ce898f05c6071c3e98373055d071e4c780b5033a232c36686d900ee442c0b782390bea17dc0fa8314825f098c0a4411991aa211484540ef83f200941f3801d0f9502d60f281191dae03b407782fd018202d4097819720e61b7436882a503c504be0f2811901de02ec05f889d01da01c476b82fd100e071c35d905b025e06441bc812b05020c84546412f83ca046407780bb113a03b40388ed705fa1aec82d80bf100e071c8c8907f07320de40958f1b060e1c9205ac1e5023203bc05d80bf113a03b40388ed705fa201c0e3812f03e241fc11f83bd06f209f483786f107ce1fdc16380b483e314ec1f8412f898a31e49524121831a07c208cc12f01ca079408c887f0aee15bc8b4812b0e89046609780bd024200b408c840b0b6e0024116805b147a04a60728256823304bc07280a5005a071c0948717198e4a448db8119080600d43b18d30825f07ec09780a30242079441680f1005a071c094867100de0294176840902061c7407e91911392083c9488852841f339c57f825111a205bc15a41fb8146079441680f1005a071c09486710206416c07e8d8504a211ba0f1c12b15fd04be0f2882d01e201bc05180a5005a071c09482ed0e7603f48c8812f0dfa14ec273412f83ca20b407880a3005a071c09081290ce2040c03780a505da1c7407e9191073204bc3708852825f0cac097917902de1c92097cb11025d04a62c18575065e17f42a188ac8243071c0f2802d2322030441680f100ca083c09081450b0615d41978203025217f41a4854310e6305c45b41c783ca00b48c881c703c6030441680f11e3e0486107817b032601bc06080a3014a079433882ed021223ec09081fa841f01bc06080a3014a079415080fd0e760bb437e88fb0a6607ee86f85570aee4aea0f1d191122d071e07780c1122d065637083bd057206548c88d2c832b029c74985cd0ec5052609586788123175c016801b0bee18ec0b786110d8210cc4c480910432003c8518804826f1c1439a8e1a82030404021915f100205d40c085b90e2e04dc0e64001825600020a1cf4d21910506663892f1a65049e67382e525c504960ef8e5480d71c1470d4003800601ac52c40c78c0e11648b640c380b603c2014c02909122172035c02d16420494061835d00d5030e0f181db13cd01ae4e9802d0006030c6e887b50f06031c03585c103f6093a092c02d0006030c09289c315c2076c1b2804d1ba2467c3db8add10520e1a092c1e90925031e016800301862ad452089b30e620d441b287b50ebe1e0c063806b0b82093c1918142818f00b455a89b303b6052455b40c3803a2ad416c8a4080072b4400180c3003a134c1068a8303fe26cc0168ab5024e2ada061c0c304ae084410784ef03d2467c2058fe5236e) (ReplayFast.packedGroup 6 0x23f44d4834b122607a4276407d806a00b4325811300fa1b4c3638007013a055c47e802d0bf901f6325803500fa210421f83330d4607341c48119082a013208cc07d0c9615ac473407d837e046401a81272232008450181d506920b8432c807c824f02ec0e2864b02260de483c837302520dbc17581f906e619c407641198c96044c01a854f0232071402d87ef06f1046626488408227062c05f856a81730ccc0fc837904ee132205ac7c1088102760fc872b01820702041ca030756027203ec391013900d636b86e3006a020c94681130dae1b8c041928d006a1b2c32581f900fa1cac27684ef124a0fd482088e9048901f633384ee806300c47068df31aa637fc2ca807c81071b840418021073219641df87ff0fde080417087ef013b04ac50189af02220f4c19240358dc2027401a92ab06fe0ef4371895b0dae1b84946836f2122120450182bb154205b45524035a5560dfc1de86e312b61fac36b86e10732025c041928d21220dbc0eb8a03005a094c0888e211bf6389c3138035027e2b2204ec637013a020c37180b525560dfc4ad87eb004202e46e78147022a0dbc84882591c4d02e609592e314062a7c1e88a9a813b192c37192ab0fd6020c1cc802103f2199c05c86c10fde027450140b9a5560dfc32586cb0dae020c055817b06de02e409340b58c960bdc00c92ab06fe1b8c05580830dae1b2c1cc81f9016a199c395817b025602e49278643094a06e42b088a1091a23bc23640b989aa110a05ac0b50c960bdc00c92ab21a21fac05580830dc61b5c3658561037204ac05c861d094a0dbc3f78119045a05da05cc6d702f6159c13940b5a5560dfc04186d70d960e6409588a1091a18440d6819e813b05bc04e40ab8c96168c25d866e813b1cac4aa8aa3153211843578f9d02ce3812041c0ad0043008404180b5232202ac1de8373017218dc026824b19d23d9c04e845f03ae485c3d140ab8106008405a80ab01730a3c88540ab81060dcc0268021016a33a44318906813b3dbc1258f6d0c6e07ba010c08306e6008436f86e1013a067404184bf0b3e464467484e9247625a425590b720b606ca04ec083004202746748c3f055d02761b98083804202e409d80830302010c25f8384810704ec05c81730156008404e86e1016a05e41008083038609fc1ac40838b3e1b84041866e82f304ec05c817323c6008404e86e1016a05e4041c64b083205bc04141798b3e05e40e1866e82f3167c37086d304fe020c13d85fc827702e4010809d0dc21b7c05a81c503121e5205cc021013a1b7c370819d017219142cf84bf0cdd02e601091911402008404e86c70da60b2c1e686e10dbe067405c91e30fa2420c2cf80b5003616242d88255250a0dba05cc021013a1b8436f819d0b3e1b1c36980b5003602e2055c021013a167c37086c70da61b7c05a801b0156067414980b98bb202e432587eb1102082c2d886810ba2231a05cc09d0bb2008437086c70da602d400d905b074e09bc05c82cb0e42230a05cc5d90b3e1c4c32280b9110102ae00e8021013a167c37080b5003646440b9817900864c640ca82a31752062405581c50276065c26f87130e2a11542fa8184832b00840bc809d016a010c0c480ab032e0cec0ca41978876070c4614195867e09520c2d06d05e905e60b991e3003a02d45d4809d00421b843c3808282e7008404e859f0d8e1b4c922882520b6192c44082110d02370a0a9cf5b1d320c2c706411389da1a0c0bd400180021e2a06ec0011029027604e8153022605e405a919102e624cc23283e4813b00848c88179022602d4268848305521ee40a9809d0cb2065404b818501ba41b458481630ce605ec7bc4195843a17c4276872902f50616010898d232205e408980b509a2120c15487b902a6027432c809701ba2c24339817b0a9e218c04384af09da0dbc5f3890d080a17844c28a0881bb264c06e89f282f71b5c36582ca82a7044c0bc80b52322134410082a90f72203413191c1116a21ac561411382f202d48c8801d04c600844ca872d040216a4089809d0cb205ec91991c107320e6c40491df106e1a3c0d2895f152a26ec543928910a2054c906810f012e071c0cb417b803a0dda0bcc09d0fc105de100894682c700748f94113a32202d404e80210fc2044c371812f843a04ba089c09d00421b5436482cb016a0a8c4c2825b01b7233c12b409d813a02d400d80210c321854453898c813b02d406d809d16ad036e04e816f016a1ac40b1825504b6015406d82051fda35fc6b1858d040235fc7b08f6f1e2a366c3198960813b027405a9191049221840a440dba32202d412480210dc608740a4409d869205bc01080b52322027428885330a761b8c26184c11752163c08990ab01b606f404141138c2641b47c38f9b1c0a127c424409d816a125c0bd8187013a032c53c409d892e061c0bd80b50226095c04e853c822702d424b817b030e032e17e8984813b095c5ae834705e1020e34a8271060a376a010c9990196020c01080b50036044c0bc81770e6a095412d8055013a1e44235816f0705027604e819c82ef044c04180b5019605da0bcc113010602d40658c990fc205de2d483828227020c01080b504aa2efc12d40cb8196020c01081130e261c2464c86130c2e008c0bc8177241e203c10688db11e20d020bbc113010605bc30e8613016a)) (q (ReplayFast.packedGroup 6 0x25fa054c00f0a92011443680a9019304ac1c140a9801e018c07291690aea0134022806f0e3a0dba031c287001f429c007825b0496018c022886d134a250403380de80c7001400780630256106a031c063001e096c016824b00720114436812b0f9a3a4a031c00f049601144368403233e00b48db84e30256156a020c1e919ee46da009c0a302620512007c04510da10a4009800f09d9004e00291b7095a0332007c0451dbe01144368005001e306c08984f2801f02b40f3801b008a001485387950332018c3a9400da4b2227c1e24005801a00148b4856d21d215d42b791b70fa64b7c02285bb0c6e003c02b819703fa039c82080e5054e0c4c0208159030a050c64c82c4801f00143e980eb0bc6003c93e823d1fdd003e2dd80eb000a1f4c00685e30c6e05ec6968403007100360f0800522d215b48db84e3081a032400b819721d215bc96f8045214e02a40a281e70362158486f818a800b03ac0be8005096a24bc8c9812b1f51001685385bb000a04ac0f84005824e1684850800d0026001400786db0d9e132c15284d508560d2c30882b881af04ac012400f800a049c2d090a1001a464c853817d01f2003c2ff87d50a0e103420584e3058a0f6c27e400f8bae1684850800f086e1114009800d01f203d436d81ce800b429c2dd816502d200142dd90a7024e05940b4819d01ae0c8c0b38dc082d306740b4831b028d05a60b48d4f02d6051a0b2c19d033635ec7628de902ca051a0cdc901000b0c7418f800482d305a40a34127a14e03ac2dd812b024d059e0b3814682fb133c2568344828703ac2dd905d1dda15241918e608083030402b804106da0a9c343815909fe32640b7891081d716ec075817d125e0fbc2b683f1001a1034267906f028505f625e80eb0b7604ac3b341439ca23b8c191904e81d703ac0a1817c832b25c42328b2882fb09a4696414381d602c40a1817d096a12f40ca840501da4a8402085750336051c0958065005a06ac1cc819f1f5a44bc352419f8256369c3118b39155a276a0cdc1e50f5d06560a1819701d903ae0a1817d09c607840ca80c101d6065e950856d257506560be84e303da07f412b817d09c6179c0ca81e1097a16ec22682b70b861bda0a1c17d096a12f42f385bb22d215b40a18637032e138c0f081ed2576113412b919f056e07c20cbc17d0bce18dc0a191690ada43a42ba856f008a12d425e85bb016234b406081970806015c0c280e702de259432a8024832f013401c812b118906565e481e083171c243c0418989c62cac4ed83e1167d050e0be84bd0b7604ac37b812b22d215d42b7856d008a05f425a84bd0bce16ec311818902862d042118c9911ee061687481848313188c09591690ada43a42ba804502fa179c2dd86b10d6a18dc2118d1100ae4aec82084e31a5a44240ac836c830b015c95d904109c634b41b6868709fd050e016814312f6116c2328b1917922cf20bec92f23fa0fc400683ef0ada1034267817d002215c483791b70b7606140958fa6830b108c653844b198105f666f84231dd505ee2dd905502f612f41918e5682f70fbc1f8892f0ada003495f904c82f300842ff417782ee11644fb8b7507c22da20bbc9e316b60f845a64173833a051a0b6c12b1bf5037e0b680df0c9905b66698d611959056e1158146823707948f082a10b72067408d819a82af1ac431085ff135e17a40a3812b077611f20a3c99b1452051c510812b07c1051e51483611452051c512812b06fa1fb427d802d126d051e0a38739005a24dc514899b0256253422d90bb143d051e0958a2913360da439681db07b2051c50b8a270b7a254431889371cee07a41458a29144e266c1b48147142e1a0c09c812b13f605f40ff85da828f266c514835b028e289c09586770b7a19ec41f87bb1111051e514872d005a24dc0959174827f1c8c413884b05cd04ee0039178825f03fc60a405380a2014c22740e980f6079407441298386311a093ce0d1f6e0c8c74c4119926e14844ba4107807e489c07bc4db0239037e18b8294819b2f9c1b740cb803a224a04ec12b0449022e01e90bf0592200c06540838b3233b200fc1f90c96223403e803506de044c19a8083003e027404586df0da61b1c47e820b05e603dc39580cc811707e4325888d0226037c04e866f19ee020c00f807d006a008491b812e803f06fc01a801f011644643c3408381be0dbc199833520f2008403e87ff069200d4170865902b6041c2cf92370105041e83c80df06de0ccc0e6864b087e0e2419a815b06e600841fe827500fa00d43378cf7020e153c1318a030fb648dc33041078c9619bc19a81f90da60d2c16a40df86de0cd483c802100fa00d432581f9036a06e40f58737013a19bc2ee853511de42fc17987870aee09b488c409d80fa0d2401a82e10cb2167c01087ff015a020e010821d010501f60fc807d0ada199c1b7907906e6044c19a833300de01c404e860103d213ba04ec07103f2030438b904105d6037c275407d806a0274083864b0d4631040c582f9003e473c2a787d103f21aa4364807d0042280c0f4802d0226039c27681a907161172083c64b006a041c83c818b06e61b5438f809d00fa0084089806500e2039c5fe821d044a280c12082c2822741e44734107806a02741c686ec813b01f40db81b5006a192c0fc86d30d8e001c0838395066a) (ReplayFast.packedGroup 6 0xbc32c8f9f11922f4405388df0fbe218413e85d906fe074410c921f03061322037c7790f8a014c24a80311a123a4c017859b00de0fac7c3406f8cb2014c25e876280a7014c749876300b33e7c0188d09214e3cfa029c0531f36069c702849f09363e1c7ce85a322020e341388f7880a700c44648053034e3812029c10f00d6168c749830b24763d5a018c031011a014c02c876700d73e1c7498e0510160c2c7ab864b006a440c2f2873f10c20b6c44c4059806238140298f8709523e8c54791011015014e0188e051d2630443a64031800600fc0398ba1097e006401f80f711bd007e25c8052800700c400e801f0006013403889f500b202c403780e080b300c44fa801d003e3d9a018c003003e00c40168935012a26bc032802d06be1ccc120811f2466280c1d6802104cd00c600f8003012a26e41af802d15861cc449a80650482280c01080f31fe1007e001801f005a03aa00fc36f1346000c04a804d00e200b4035801f01623c7c06092190062107402c834d00df02a41f8406b8006025400e804d00e201ac058886102c6140407280131ef101ae0f2804d073e13b202cc0af17ba216c04480c5000a1042018c58710b63d1200fc86124ee0caa006ce99061a3d6a001c0590062000c0f4804d00e20dbc00688550789003600680950006268c018805900d614ac1b7807b23fa07a40268071081e007c04f90fd017235fc0958d89153501ae39b88a300fa103a006c0590062025403d800c80b300c446c83c90b0a02542718059043a028202cc04d00de2f7400787a70b1500c600181e9009a01bc038802100b2039401885370ac20dbc38286050e3900c601080590cda0394074804d00de03bc0184059992a00840f4804d00de01c40df80bb00b214dc572806b07be07dc04240598042000c4d1804d00de01c41b7840f03f247dc38b834305f5000e02c8003157e02740f480cf078e21fc035857723fa41040f140cf992a000e0268203013a016400181e900de01c404380e50b72036438e8109001e033c1a793130786012c84881fa819f0274007804d01ca080c03781e900b2021c06c82a7065a1cec0d889eb0166225c0f1409d80060f242c2804d00e207a402c80cf039602740a340cf97fa0b5c08e80fb037e02fc130409d800600b408889df02ae276a02cc059012a000c04e83c905321614050c02d0141027602682030e760164001809500de01c40168c950176027417d82990d760e3c29280a192362a8a04ec1e900b232541e3806b23fa02ec02682030e762afc001806f00e20f040428c3d0aba14b4095809d07020a9457f409da3fa2afc09581e9009a43f41018071005a19fc11984cf15fd02160f48561047e1c1435d8e1a80d714dc0a740598006013410181e900de039402c80850a6e16e42b0811b020601aa042c0e5000607a402680710b0a0f2405780850e02003c213858a80b30394001804d0406025403780e9006200361e4800c8063039415384ea801b00b42c281cb123609e2001c04d040607a404a806f00e2008439b863d00b20efc409809d091600d408288a30a6a47f404f8031201a03941e28701021616948fe86a300420134101807112fe00347a4857f06120a7c00183ff02de191a018c0950e6e008402c804d00e2080c03783bf102602742458035114614d431e86b123fa033c0a3812b022a00c204ec05900421cdc31e874701ae016437188e480b3008439b863d012a028402c80df0a6a027206fc02101be280c34983ab0395037e04a821c81430134038809501ea008439b863d12fe153c06f80a10c96199434980e681eb0fc485085a30965037e04a854f009a01bc038837500421cdc31e80df01ce236434940e7839604340b640df80421cdc31e86b103d20254067843f01ca2364349812b00610286037807106ea1cdc31e88c10dd2089c10a83ce812b0134038802d0bfe008404a87370142250c94686df10e1028601685ff0042025439b863d128600b415c85ff001202541b780a101be089a050c04d00de001c03883750e6e07a41e5833504f603941d280a081bf025401685ff0a82239204ac02d000e039c04a829301d5025606f804d2062039c1b78ed7000e268c87c802d0bfe00840378071077e1b6c367848b06ae07e423a809502de187c2228afe81cf00b42ff8021009a01c407383c51526037e01685ff00420024818804d00e2037c4fa80f5015e11cc8208ce681eb00b400382bd01d724d40a440df93ea05bc7b3802d0e2610ec02680070bfe05bc1018021126a0e0c15e850301f9036633880e50205033607f85ec812701148fe80050b760fc40a083ef2326024c0088571092218dc6968105019a036432d865f08ce2cfa06cc96f08ce2c82066c65f08ce2d02022c12b008a00b405480b109c619a422d87408153011425a84ad000a184479b8453015206fc285870d038a001473540a9808a0014103861101b218da022c0a9008a34b2054c045000a02c43a18713001e00144038e6a808b04ac25a800509c60114054928d11b21c243a18e77031205dc22c89d1162e08dc58740a989c604ac0c484670cd1018e2338954808b12f425a800f000a0d8c3e183e902563b5c14d8188801f003c8b4857523fa12b402280050152018c2b8800d001e0114002854910da13ca006c04d01ce03941b8810317ce19c41a3800d067a))) (q (q (ReplayFast.packedGroup 6 0x194017829300c62a8a032c74b04fe17fc8c8874b00aa1cdc1508009013618fc2fe81bf084a09ec46e40558bfe17f43a590610e6e1b942eb88e50ac206e413f8781011d0146001805c807b168401cc4e300120dcc12b92bb03c5008e31f86a30baa14d4011815d092a464439b8373044602b402a85a100720dbc01e820d110900f62d4826b1d1a3dcc148873e80730e443518584806700bc1448025070600f42ff803300060174472836b00ca00e201ec02d175202b40108187188e0bdc1998247007a044a013c0991642028c4b784670e6204ac0008067004e051c042834901c606bc02840858002009c1af8084804f02448c88b25014625bc04c8b2102560d7c01340a38122016404c8b2108b22c3404ec003233d0246000835f01210266016896f0132262c22d916516190266016896f000204ac4a68b22812304ac58f811f01222e72044c7390111025e696805880bf23bc0834043833a056a00cc01902c2017a00fc043003e13aa021c0430411023e038802e808712fc0c682a1031e05d408d80a303b208c409a808e803f063415081a7003e082405181d90851007e0d3818d0542063c0ba8181008647dc091801f0202028c0ec81cd00ba02fc174808e80f334b4017406f89b6215a00fc1b7003d0196315824a80ab0a843fe405186be04f200fc1c5057d005600a804d244e015412a4015809a268c913801700a2007c3b7844709b6008400c8d81034e17fc09486210be600540f3812b222e0ee42928234802b490c1498065002900a604b8147025601bc016846313b6026404880790a2200a457783550df601bc01684630a2201e40488099012e051c0148aef13b615543af883703ba00b44ed84231b9a2cfa014c4630d4200b478b85530162030404e8b2b08f61a0c32081390a162e942709153015206d421784050052229c263803f00861e7204ec02d08c604b44ed4099812e01bc01684631419025e037802d1e2e02442a980b1018201e4288815503ca025c218809d0e861c3c1418099129603c204ec0790aa602c4288806f0182025c218815509e20794048805f013a1a8476c828309ba15f404c409d8aa602c4288807900de030404b809103ca055402f811b086200b478f86f1013a0264427909d081a0b0414185810bf205c449a40978f021c3c8c7409180de00b403c8553016202440aa80970e8613fc2188f1f03ca017c288809d09cd02662dc8098813b13c40608133054e026204bc5530a2201e4037809102aa1c3c0e480d5012d02660f283df07d9025e0f280b101820b3c278409180de00b423187ac80df01e42a980b10a2234b404b80911316147c03740918d42184490980910036199444640918e6a0244373409788ca154c0588d2d023201e44bd851d12de025c0ca837b12f1025e30892511ad101e62a9809700f2119401683fa812f02640168463012e2cca04cc46512e6025e28a806e80f3154c231910880eb02644bb85e912f501b64908aa4804f119c0338905035e01b2000c0270256000403c89d8804f00044ec802708c6276a025c0c301d9000604b89df004e276c4d785e90002274c391812b0762277432d85bd027e20dc34486f90dfe18b435f400180b2025c4ef802713b621ec2338459125627440f480c100ea051c29b84e3251a2754382870909fe114c1fc81ed013a012c00083990742494c4e7409d82aa0724141831300be12c42dc8d5a8003277433a802713b6025c4ef87230256275c1a986971382000430487f501ba13343d881a3013901d601389db08ce24ac4ee845913a2030404b89df025620ac1d987b500ea1fcc41b89d70a524a34383870909c6114c2a689d507f207b44e286750c7213341a48ab0812f26bc01389db012e46440a38cab0f6a20dc05b84e313ba27544fa8638816f26bc4e980bb13a602dc8c88147019e144428c89d7020a179c472802713b604ac4d78147075e031c4e88cab0f6e20a43d9878f0e6224ac23380d10c5e097489889c0819f26bc01389db2322051c65587b9075e04ac067892b08ce026487040cfa322051c067814b02be275a067c9af004e276c8c8814719561ee43b481d5076a274a05dc9d90a8e01ba05bc659135e009c4ed812b0752025c8c8814723061ed441b89dd13ea1a3a04bc9af0752009c4ed812b13b2087c8bb4085828e01ec05d4027805a24ac01389d908ca04ac03cc9dd13ea0df2013c02d1256077c09589dd004e2694674871b0f721d6c2a289d11792029c03c4027804e45944e8402793ba1cb439c802d1256077c095843d016e021405380b906921c6c3dc87b10fba1e4c22d83a3024a019404b89af219e033c455825d07f2009a042c02d1256116c05b843d13ba1cb409583e300ca27d40714079805a01e404240d1875e026414e40cf925627040e989d0802b005403540c5825600bc02291fc817704540b640a9815202c205cc5bb214e0322057c12b035605ca053c12b005e168402283ee81430f0401083be813f00b40bc409d87ae45f40684089816200ba042c12b1a0901ce0958d0080e30a6c58a845b12ed01be010814680d72a8c016895480b304ac01740538b5201da017c02f00a63e8c2578e9300b23814405830b0cda00d47ab405380b20482018c0051a0900be0188053005e3e8c25f84bb092a2324035402f9d2601bc32c87630062342474983191ece) (ReplayFast.packedGroup 6 0x2005c01d0015000600080268023007400840058026179c00a8013092a179c001821d0092179c00e821d069a00dc2518d6d0c3600140c88146802b0bbc254834c8027179c2ce40119d120a5c6cc4007803a031400540038006008401540038006001c00e816d0022376c17f83111bf200d40e540118652001e003800300660bba001c0212152000c03d400b805a00ba004c00900750016004803c80030024001801b000a0074006806d000a000c00d80010cba00441db40018012000c5a0800b12a20002008c00f0cba1672002c12b00122a8c001801b001a001403683611ee219740098951137d0016004800300360034036800900062a9c32e801f06922a8c00885ad0f6a1e7c1d6810f00320c9a001c009008a008439b85351146002401080170006001c00284e30166248c01480150a06096c0119243042d000e29786a1000618fc02386ee800704ac01884b1000500c62979127014100a60038382800700241c18007020a000a00fcfb5003e018c7c8401f805e3ed421184171a2200a42f74019807e152400f8019000e00340188297069a49d42098da08063069c01f808d0a9200c47c8831f00823dca018c73f092a00c201fc007003e00de006803f0096196418c831f009a328c0408d9b1b3a03347868d9f1b4a128c01b873f1b0e08a40978d82809b429c025830d06323f840268223045a152c121404d807e012c4be800d17da1dd440f877710461de43e2831f0cb2165c683884d1e1a14e435a869b0106164c7c688af0ad216f4247849d0cc5012e0d38d11214e01347c8403f807e069c2ce403f8cb2003493a80cb052e020406684211b3d003674c804b001a12fc7db804f1a1e0c7c0208f80801b00347db81a7009500360278d0f009600fc8fb800c80a308743f780a0809f01347c790a700973ecc02586c51d323834191815301563eda026c41f005d012e0258e991c1a30441918fb680973e3c0318fb280470b8c011807280772a8c2338010805b00ec682401f803e0b42002c059000a00b200cc057003101260378018802b001c00a8382808f0014022c12b000500ce0108016801f04ac00780331a09000e00180788087000c84c40418006017a00ac003002900f600180748077000c04940338006022a018c003130d00b600180708053000c0fe4023800622a200cc003244d005e00180ac8027000c4b1401180062552005c97b000701640958003008a00f2001c0130256004400180170282078c023800a802f000c0184013804600640088017232200ec003805903264a3438280290026016c019402987ce225445688f90892068446b4013802200ec052801306dd005e00881e5002d00660248011803200b40088b39025600040dd80030076013402e865906922cec2de8b00803300ec1a48059025600a45ce40178076001c02c80030085004600180ed0022057c472873703d200ec0018041009a017436481e307ea012c04e840b002e0062025c01111ca000c01d804d00ba1b24880807d009501361b9803a802307a4001919f01e202f402684e3081204ac001801101d90136001803b0cda10a2025c60d072501260018aaa80872784306804b06263b3201dc9f50172010c02c812b000622f201bc03b0d6a128c01b404382563d82005c00f001500f60018d0480733a5c20e8e8e806f02d4419401b800a17fa004c637000b029c0f1802d000e002479d8005009e0122004c01b1172001c004802d00ae489c06440098012001c01b905f014e012201bc01b02560154682401b805a006c00385f7000a00e4308803d0092018465e8036807b00e430885f7005a006c02b804d038600dc65e84e509d500e60028735005a001c79d804900ae0134143922705a6070c152824508021b3436384cf008601a41814033805a3754551402b800204440a34011801e341a004c25b000f00e40048021000e004447185a1025601440448396802300cc0048021188e1f5400380110b4200b400d809b005640c4089803c8067003c008c0090042311c3ea9235002204ac01980530816078a019c009003e00cc03b4063883a00ba01cc063000e00e48b3406382a20dca02ac5a111c644c2029c37302a2001c0168053217e004491383731e9e459400484ef09da35a42d584fd00fe0f6a029c00700a20dcc308863b1e9e0044004802104ae1f541108331007901462ec85df1a4e13f201ec621026e1f9c149852501a601aa008c36f00220dcc1098256807304ac0444011925a015c0f14009800e00241b981c323261cd42d9863a801300241e48585025600bc2848f72801316841b9903107e64284623825700222fac1e4866b044d001e004809706e6025402e80230fa6001c04f860d07ba1b8488c83911951008e00180ec801300242cf85ff00a200e401180090b3e17fc01c8051232201ec1b38227022e41e4038835300a500e600485a10bfe4644028803d02de1b942cf87370ac200bc0da875500e2009c271803903da41e40f9848a807b17fc215803d01b60dca01ec0090bfe10ac028837304a223bc01e824d081d0146004859f00a1002603180650bfe1cdc2dd805500fa05fc83085fd0bae114409d82a10012026c1659191072212dc1b784e306760ce4203800302990196031805180a20dca031c0550bfe464405680630dbe069c05740638bfe01548c880ad0e96)) (q (ReplayFast.packedGroup 1 0x600e8007000a01440008024800b001c002859c800f000c8ae82ef003a001c006805100220c2c01c802e800b001c00e800d0cb20012000c00322ba) (ReplayFast.packedGroup 0 0x100120162000c00300360014000854f010e010c0054005801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28590 : (runProg 6 (evenMask 217) (s28590,get4 s28590 0) p28590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R Z7690 u104 104),(R u1 Z4 1)⟩,⟨Z922,(R Z5076 u86 86),Z922,Z922⟩,⟨Z1785,(R Z6218 u82 82),Z1785,Z1785⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7086 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4098 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,(R Z5344 u86 86),Z1084,Z1084⟩,⟨Z2115,(R (R Z6642 u104 104) u116 116),Z2115,Z2115⟩,⟨(R u127 Z3062 127),(R Z7193 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4640,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1291 26),(R Z5648 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2331,(R Z6794 u88 88),Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R Z7340 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,Z4884,Z708,Z708⟩,⟨Z1480,Z5958,Z1480,Z1480⟩,⟨(R u113 Z2535 113),(R Z6916 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,(R Z7520 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7738 u116 116),(R u65 Z29 65)⟩,⟨Z969,(R (R Z5159 u38 38) u102 102),Z969,Z969⟩,⟨(R u36 Z1834 36),(R Z6363 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2859,(R Z7111 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z272 u38 38),Z4194,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1130,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1130,Z1130⟩,⟨Z2146,Z6716,Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7217 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4724 u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1307 26),(R (R Z5799 u38 38) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2364,(R Z6832 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3265 63),Z7412,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4921 u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1504 32),Z6026,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2573 113),(R Z6950 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R (R Z7550 u88 88) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7784 u116 116),(R u65 Z65 65)⟩,⟨Z985,(R Z5201 u86 86),Z985,Z985⟩,⟨Z2001,(R Z6438 u116 116),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z7137,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4334 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,(R (R Z5406 u86 86) u124 124),Z1188,Z1188⟩,⟨Z2179,Z6742,Z2179,Z2179⟩,⟨Z3200,(R Z7240 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4775 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1389,(R (R Z5815 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2401,(R Z6867 u104 104),Z2401,Z2401⟩,⟨Z3320,(R Z7458 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6110,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u36 Z2666 36),Z6991,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3635,Z7584,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1046,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1046,Z1046⟩,⟨Z2040,(R Z6558 u116 116),Z2040,Z2040⟩,⟨(R u26 Z2984 26),Z7168,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z377,(R (R Z4592 u38 38) u102 102),Z377,Z377⟩,⟨Z1235,Z5491,Z1235,Z1235⟩,⟨Z2241,(R Z6760 u82 82),Z2241,Z2241⟩,⟨Z3221,(R Z7270 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z669,(R (R Z4797 u86 86) u124 124),Z669,Z669⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5855 u124 124),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R Z2504 u104 104),Z6897,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3437,(R Z7502 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z767 15),(R Z5033 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7042 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3692,(R Z7645 u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7702 u116 116),(R u1 Z12 1)⟩,⟨Z940,(R Z5082 u86 86),Z940,Z940⟩,⟨(R Z1813 u100 100),(R Z6230 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7091 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4112 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1088,(R (R Z5350 u86 86) u124 124),Z1088,Z1088⟩,⟨Z2122,(R Z6663 u116 116),Z2122,Z2122⟩,⟨(R Z3092 u44 44),(R (R Z7202 u82 82) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1295 26),Z5688,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2343,(R (R Z6799 u88 88) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z7369,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,Z4891,Z712,Z712⟩,⟨Z1490,Z5970,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6934,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R Z7525 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z7752 u104 104),(R u65 Z34 65)⟩,⟨Z973,(R (R (R Z5163 u38 38) u102 102) u124 124),Z973,Z973⟩,⟨(R Z1893 u38 38),(R Z6379 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2878,Z7117,Z2878,Z2878⟩⟩,⟨⟨(R Z295 u102 102),(R Z4264 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1168,(R Z5393 u86 86),Z1168,Z1168⟩,⟨Z2156,Z6729,Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R (R Z4735 u76 76) u86 86),Z512,Z512⟩,⟨Z1341,(R (R Z5803 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2375,Z6839,Z2375,Z2375⟩,⟨(R u63 Z3269 63),Z7432,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4935 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6034 u82 82),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2597 49),(R Z6957 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R Z7555 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R (R Z7800 u104 104) u116 116),Z88⟩,⟨Z989,(R Z5207 u86 86),Z989,Z989⟩,⟨Z2019,Z6454,Z2019,Z2019⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4356,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1192,(R (R Z5415 u86 86) u124 124),Z1192,Z1192⟩,⟨Z2189,Z6747,Z2189,Z2189⟩,⟨Z3209,(R Z7246 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4781,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,Z5820,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6881 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z7472 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),(R Z4987 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6126,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2701 49),Z7007,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3654,Z7604,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4030,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1070 u86 86),(R Z5310 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,Z6566,Z2050,Z2050⟩,⟨(R Z3012 u124 124),Z7172,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4602 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1248,(R Z5506 u124 124),Z1248,Z1248⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z6765 u88 88),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3225,(R (R Z7277 u82 82) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z690,Z4835,Z690,Z690⟩,⟨(R u32 Z1413 32),Z5861,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2518 49),(R Z6901 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7506 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),(R Z5039 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6178 u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R Z7049 u82 82),Z2768,Z2768⟩,⟨Z3701,Z7658,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7715 u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z950,(R Z5087 u86 86),Z950,Z950⟩,⟨(R u36 Z1819 36),Z6290,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2840 127),Z7095,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4128 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1092,(R Z5357 u86 86),Z1092,Z1092⟩,⟨Z2134,(R Z6691 u116 116),Z2134,Z2134⟩,⟨(R Z3096 u44 44),(R (R Z7206 u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),Z4694,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1299 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2348,(R Z6805 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z7396 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,Z4898,Z716,Z716⟩,⟨Z1495,Z5990,Z1495,Z1495⟩,⟨(R u49 Z2545 49),(R Z6939 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3531,(R Z7530 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,Z7765,(R u1 Z40 1)⟩,⟨Z977,Z5178,Z977,Z977⟩,⟨Z1912,(R Z6399 u88 88),Z1912,Z1912⟩,⟨Z2884,Z7124,Z2884,Z2884⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4282 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R Z5398 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2166 108),Z6733,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3177,(R Z7228 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R Z4748 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,(R (R Z5807 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2381,(R Z6849 u104 104),Z2381,Z2381⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7441 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4944 u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 Z1515 32),Z6063,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2633 113),(R Z6975 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R Z7563 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R (R Z7830 u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z1004,Z5221,Z1004,Z1004⟩,⟨(R Z2027 u104 104),Z6494,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7152 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z357,Z4454,Z357,Z357⟩,⟨(R u32 Z1196 32),(R (R Z5474 u38 38) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2218 108),(R Z6751 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3213,(R (R Z7254 u82 82) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),(R Z4786 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1398 26),Z5832,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6886,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R Z7489 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u32 Z1617 32),Z6138,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2719 49),(R Z7021 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R Z7631 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z179,(R Z4052 u76 76),Z179,Z179⟩,⟨Z1075,(R Z5319 u86 86),Z1075,Z1075⟩,⟨Z2104,Z6579,Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7177 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4610 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1280,Z5628,Z1280,Z1280⟩,⟨Z2295,(R Z6779 u88 88),Z2295,Z2295⟩,⟨Z3229,(R (R Z7290 u82 82) u116 116),Z3229,Z3229⟩⟩,⟨⟨Z694,(R (R Z4870 u38 38) u102 102),Z694,Z694⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5869 u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),(R Z6905 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R Z7511 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6194 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2778 u38 38),Z7067,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3716,(R Z7671 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7730 u116 116),(R u65 Z25 65)⟩,⟨Z964,Z5124,Z964,Z964⟩,⟨(R u36 Z1825 36),Z6310,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2849 127),(R Z7100 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z4178,Z261,Z261⟩,⟨Z1096,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1096,Z1096⟩,⟨Z2142,Z6710,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z492,(R Z4714 u124 124),Z492,Z492⟩,⟨(R u26 Z1303 26),(R (R Z5795 u38 38) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2355,(R Z6826 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7401 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,(R (R Z4905 u76 76) u86 86),Z720,Z720⟩,⟨Z1500,Z6007,Z1500,Z1500⟩,⟨(R u49 Z2549 49),(R Z6946 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R (R Z7539 u88 88) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R (R Z7779 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z981,(R Z5195 u86 86),Z981,Z981⟩,⟨(R Z1922 u102 102),Z6411,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7130 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4302 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1184 32),(R Z5402 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2175 108),Z6737,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3196,(R Z7236 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4765,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1376,(R (R Z5811 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2390,Z6855,Z2390,Z2390⟩,⟨(R u127 Z3298 127),(R Z7446 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4948 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),(R Z6091 u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2645 u116 116),Z6982,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3618,Z7567,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u76 76),Z7839,(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5278 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u36 Z2036 36),Z6538,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,(R Z7157 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z369,(R (R Z4480 u38 38) u102 102),Z369,Z369⟩,⟨(R u32 Z1200 32),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2225 108),(R Z6755 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3217,(R (R Z7258 u82 82) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R Z4792 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1402,Z5836,Z1402,Z1402⟩,⟨Z2478,Z6890,Z2478,Z2478⟩,⟨Z3395,(R (R Z7498 u88 88) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6158 u116 116),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2733 113),(R Z7038 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,(R Z7640 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4076 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1080,(R Z5324 u86 86),Z1080,Z1080⟩,⟨Z2109,Z6598,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4618 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R Z5636 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,(R Z6790 u116 116),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R (R Z4874 u38 38) u102 102) u124 124),Z704,Z704⟩,⟨(R Z1469 u31 31),Z5915,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2531 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7515 u88 88) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5057 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R Z6202 u82 82),Z1765,Z1765⟩,⟨(R Z2800 u102 102),(R Z7082 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3733,(R Z7685 u116 116),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7694 u116 116),(R u1 Z7 1)⟩,⟨Z927,(R (R (R Z5079 u38 38) u86 86) u102 102),Z927,Z927⟩,⟨Z1808,(R Z6219 u82 82),Z1808,Z1808⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7087 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4100 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,(R Z5345 u86 86),Z1085,Z1085⟩,⟨Z2116,(R Z6650 u104 104),Z2116,Z2116⟩,⟨(R u127 Z3063 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1292 26),(R Z5650 u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2338,(R Z6795 u88 88),Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7352,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z709,Z4886,Z709,Z709⟩,⟨Z1481,Z5960,Z1481,Z1481⟩,⟨(R u113 Z2536 113),(R Z6918 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3510,(R Z7521 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7739,(R u65 Z30 65)⟩,⟨Z970,(R (R Z5160 u38 38) u102 102),Z970,Z970⟩,⟨(R u36 Z1837 36),(R Z6366 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2871,Z7114,Z2871,Z2871⟩⟩,⟨⟨Z275,(R (R Z4218 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1153 u31 31),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2153,(R Z6717 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R Z7218 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4732 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1308 26),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2367,(R Z6836 u116 116),Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z7422,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4924 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1506 26),Z6027,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2575 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,(R (R Z7551 u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7793,(R u65 Z66 65)⟩,⟨Z986,(R Z5204 u86 86),Z986,Z986⟩,⟨Z2002,Z6442,Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z7138 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4336 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,(R Z5412 u86 86),Z1189,Z1189⟩,⟨Z2181,Z6744,Z2181,Z2181⟩,⟨Z3201,(R (R Z7241 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z589 u44 44),Z4776,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1390,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6868 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z7459,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4959 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6114 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u36 Z2667 36),(R Z6994 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3637,(R Z7585 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1048,Z5288,Z1048,Z1048⟩,⟨(R u36 Z2047 36),(R Z6559 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2986,Z7169,Z2986,Z2986⟩⟩,⟨⟨Z378,(R (R Z4593 u38 38) u102 102),Z378,Z378⟩,⟨(R u26 Z1236 26),Z5500,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2269 108),(R (R Z6761 u82 82) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3222,(R (R Z7272 u82 82) u104 104),Z3222,Z3222⟩⟩,⟨⟨Z671,(R Z4798 u86 86),Z671,Z671⟩,⟨(R u26 Z1410 26),Z5856,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2510 49),(R Z6898 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3439,(R Z7503 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5035 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6167,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7043 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3694,(R Z7649 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,Z7703,(R u1 Z18 1)⟩,⟨Z941,(R Z5084 u86 86),Z941,Z941⟩,⟨(R Z1814 u100 100),(R Z6231 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R (R Z7092 u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4116 u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1089,(R Z5351 u86 86),Z1089,Z1089⟩,⟨Z2125,Z6670,Z2125,Z2125⟩,⟨Z3093,(R (R Z7203 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4684,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1296 26),Z5693,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,(R Z6802 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z7376,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,(R Z4892 u124 124),Z713,Z713⟩,⟨Z1491,(R Z5974 u88 88),Z1491,Z1491⟩,⟨Z2541,Z6935,Z2541,Z2541⟩,⟨Z3525,(R Z7527 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7753 u104 104),Z35⟩,⟨Z974,(R (R Z5164 u38 38) u102 102),Z974,Z974⟩,⟨(R Z1894 u38 38),(R (R Z6390 u88 88) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2880,Z7118,Z2880,Z2880⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4266 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,(R Z5394 u86 86),Z1171,Z1171⟩,⟨(R u108 Z2163 108),Z6730,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3165 127),(R Z7225 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1361,(R (R Z5804 u38 38) u102 102),Z1361,Z1361⟩,⟨Z2377,(R Z6841 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3270 63),Z7433,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4937 u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6046 u88 88),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2598 49),(R Z6958 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R Z7556 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R (R Z7820 u104 104) u116 116),(R u1 Z91 1)⟩,⟨Z990,(R (R Z5213 u38 38) u102 102),Z990,Z990⟩,⟨Z2022,(R Z6482 u116 116),Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R Z7145 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4368,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1193 32),(R Z5416 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2212 u44 44),(R Z6748 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,(R Z7247 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),(R Z4782 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5824,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6882 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R Z7486 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R Z4988 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6130,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),(R Z7018 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3656,Z7611,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4034,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1071 u86 86),(R Z5314 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2054 u38 38),Z6567,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7173 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4604 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1273,(R (R Z5589 u38 38) u102 102),Z1273,Z1273⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6767,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3226,(R (R Z7280 u82 82) u116 116),Z3226,Z3226⟩⟩,⟨⟨Z691,Z4843,Z691,Z691⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5864 u124 124),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6902 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7508 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5042 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1737 u38 38),(R Z6182 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2775,(R (R Z7050 u82 82) u116 116),Z2775,Z2775⟩,⟨Z3703,Z7659,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R Z7716 u104 104),(R u65 Z22 65)⟩,⟨Z951,(R (R Z5093 u38 38) u102 102),Z951,Z951⟩,⟨(R u36 Z1821 36),(R Z6294 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2841 127),Z7096,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4154 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R Z5359 u86 86),Z1093,Z1093⟩,⟨Z2135,(R Z6703 u116 116),Z2135,Z2135⟩,⟨(R Z3097 u44 44),(R (R (R Z7208 u82 82) u88 88) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4696,Z472,Z472⟩,⟨(R u26 Z1300 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2351,Z6817,Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7397,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R Z4899 u124 124),Z717,Z717⟩,⟨Z1496,Z5991,Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R Z6943 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R (R Z7532 u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7766 u116 116),(R u1 Z41 1)⟩,⟨Z978,Z5184,Z978,Z978⟩,⟨(R Z1918 u102 102),Z6402,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7125 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z300,(R Z4294 u86 86),Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z5399 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2171,(R Z6734 u88 88),Z2171,Z2171⟩,⟨Z3191,(R Z7229 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4749 u76 76) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1370,(R (R Z5808 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2384,Z6850,Z2384,Z2384⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7442,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4945 u76 76) u86 86),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1516 32),Z6066,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2634 113),Z6978,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R (R Z7564 u88 88) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R (R Z7831 u104 104) u116 116),(R u65 Z116 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5243,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),Z6495,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7154 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z365,Z4456,Z365,Z365⟩,⟨(R u32 Z1197 32),(R (R Z5476 u38 38) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2219 108),(R Z6752 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3214,(R Z7255 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),(R Z4787 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1399 32),(R Z5833 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2454,(R Z6887 u88 88),Z2454,Z2454⟩,⟨Z3380,(R Z7490 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z6142 u104 104),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2727 113),(R Z7034 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3666,Z7632,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4058 u76 76) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1077,(R Z5320 u86 86),Z1077,Z1077⟩,⟨Z2105,Z6586,Z2105,Z2105⟩,⟨Z3018,(R Z7179 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4612 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),Z5629,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,Z6783,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R (R Z4871 u38 38) u102 102),Z695,Z695⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5870,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6906 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R Z7512 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5052 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6195 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2779 u38 38),(R Z7068 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3719,(R Z7672 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7731 u116 116),(R u65 Z26 65)⟩,⟨Z965,(R (R Z5129 u38 38) u102 102),Z965,Z965⟩,⟨(R u36 Z1828 36),Z6346,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2850 127),(R Z7104 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z268,(R Z4184 u124 124),Z268,Z268⟩,⟨Z1097,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1097,Z1097⟩,⟨Z2143,Z6711,Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,(R Z4716 u124 124),Z503,Z503⟩,⟨(R u26 Z1304 26),(R (R Z5796 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2358,Z6828,Z2358,Z2358⟩,⟨(R u127 Z3262 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z721,(R (R (R Z4912 u38 38) u76 76) u102 102),Z721,Z721⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6019 u116 116),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2550 49),(R Z6947 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3546,(R (R Z7546 u88 88) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z7780 u104 104),(R u1 Z45 1)⟩,⟨Z982,(R Z5196 u86 86),Z982,Z982⟩,⟨Z1923,Z6414,Z1923,Z1923⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7131,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4310 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1185,(R Z5403 u86 86),Z1185,Z1185⟩,⟨(R u108 Z2176 108),Z6739,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3197,(R Z7237 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z562 u76 76),(R Z4768 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1377,(R (R (R Z5812 u38 38) u102 102) u124 124),Z1377,Z1377⟩,⟨Z2393,Z6862,Z2393,Z2393⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7450 u116 116),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4949 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,Z6098,Z1520,Z1520⟩,⟨(R u36 Z2653 36),(R Z6985 u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3619,(R Z7571 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R Z7850 u116 116),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5279 u38 38) u102 102),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2037 36),Z6546,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,Z7159,Z2977,Z2977⟩⟩,⟨⟨Z372,Z4498,Z372,Z372⟩,⟨Z1201,(R (R Z5480 u38 38) u102 102),Z1201,Z1201⟩,⟨Z2229,(R Z6756 u82 82),Z2229,Z2229⟩,⟨Z3218,(R (R Z7262 u82 82) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),(R Z4793 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1404,(R Z5837 u124 124),Z1404,Z1404⟩,⟨(R Z2479 u44 44),Z6892,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3397,(R Z7499 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6159 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,Z7641,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1081,(R (R Z5325 u86 86) u124 124),Z1081,Z1081⟩,⟨Z2110,Z6599,Z2110,Z2110⟩,⟨(R u127 Z3056 127),(R Z7190 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4620 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5640,Z1287,Z1287⟩,⟨Z2318,Z6791,Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R (R Z7317 u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,(R (R Z4875 u38 38) u102 102),Z705,Z705⟩,⟨(R Z1470 u31 31),Z5931,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2532 113),(R Z6913 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7516 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5064 u38 38) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u36 Z1770 36),(R (R Z6206 u82 82) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2801 u86 86),(R Z7083 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3739,(R Z7686 u116 116),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z7695,(R u1 Z8 1)⟩,⟨Z938,(R Z5080 u86 86),Z938,Z938⟩,⟨Z1809,(R (R Z6222 u82 82) u116 116),Z1809,Z1809⟩,⟨Z2806,(R (R Z7088 u88 88) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),(R Z4104 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R Z5348 u86 86),Z1086,Z1086⟩,⟨Z2119,Z6659,Z2119,Z2119⟩,⟨(R Z3068 u124 124),(R (R Z7199 u82 82) u116 116),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4668 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1293 26),(R (R Z5676 u38 38) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2339,(R Z6796 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z7355 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,Z4888,Z710,Z710⟩,⟨Z1482,(R Z5962 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z6931,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R Z7522 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7740,(R u65 Z31 65)⟩,⟨Z971,(R (R Z5161 u38 38) u102 102),Z971,Z971⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z6374 u88 88) u104 104),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2872,(R Z7115 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z284,Z4242,Z284,Z284⟩,⟨(R Z1154 u31 31),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2154,Z6720,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4733 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1311 26),(R (R Z5801 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2369 u38 38),Z6837,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3267 63),Z7423,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1507 26),Z6030,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6955 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3578,(R Z7553 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7794 u116 116),(R u65 Z68 65)⟩,⟨Z987,(R Z5205 u86 86),Z987,Z987⟩,⟨Z2015,Z6446,Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z7139,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4348,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1190 32),(R (R Z5413 u86 86) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2182,(R Z6745 u116 116),Z2182,Z2182⟩,⟨Z3203,(R Z7244 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R Z590 u44 44),Z4778,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1392,Z5818,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6871 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,Z7460,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6118,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2669,Z6999,Z2669,Z2669⟩,⟨Z3639,Z7587,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4014 u38 38) u102 102),Z141,Z141⟩,⟨Z1063,Z5289,Z1063,Z1063⟩,⟨(R u36 Z2048 36),Z6562,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2997,(R Z7170 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z380,(R (R Z4596 u38 38) u102 102),Z380,Z380⟩,⟨(R u26 Z1239 26),Z5503,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z6762 u82 82),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3223,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3223,Z3223⟩⟩,⟨⟨Z688,(R (R Z4804 u38 38) u102 102),Z688,Z688⟩,⟨(R u32 Z1411 32),Z5857,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2514 49),Z6899,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R Z7504 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z786 79),(R Z5037 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6170 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R Z7044 u82 82),Z2750,Z2750⟩,⟨Z3697,(R Z7653 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7704,(R u65 Z19 65)⟩,⟨Z948,(R Z5085 u86 86),Z948,Z948⟩,⟨(R Z1815 u100 100),Z6242,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7093 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4120 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1090,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1090,Z1090⟩,⟨Z2130,Z6671,Z2130,Z2130⟩,⟨(R Z3094 u44 44),(R (R Z7204 u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,(R Z4688 u124 124),Z455,Z455⟩,⟨(R u26 Z1297 26),(R (R Z5789 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2345,(R (R Z6803 u88 88) u116 116),Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z4893,Z714,Z714⟩,⟨Z1492,Z5978,Z1492,Z1492⟩,⟨(R u49 Z2542 49),Z6936,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3527,(R (R Z7528 u88 88) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,Z7755,(R u1 Z36 1)⟩,⟨Z975,Z5169,Z975,Z975⟩,⟨(R Z1896 u38 38),(R (R Z6391 u88 88) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2881,Z7119,Z2881,Z2881⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4278 u38 38) u86 86) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5395 u86 86) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2164 108),(R Z6731 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3166 127),(R Z7226 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4745 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1364 u31 31),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2378,(R Z6845 u116 116),Z2378,Z2378⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7434,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4939 u76 76) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6050,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2610 49),Z6970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3594,(R (R Z7561 u88 88) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7821 u104 104),(R u1 Z92 1)⟩,⟨Z995,Z5219,Z995,Z995⟩,⟨(R Z2024 u104 104),Z6486,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z7146,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R (R Z4434 u38 38) u102 102),Z349,Z349⟩,⟨Z1194,(R (R Z5417 u86 86) u124 124),Z1194,Z1194⟩,⟨(R Z2214 u44 44),(R Z6749 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,(R Z7248 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z634 15),Z4783,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1396 26),Z5827,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6883,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R Z7487 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4989 u76 76) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6131,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z7019 u104 104) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3660,(R Z7617 u104 104),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z162,Z4036,Z162,Z162⟩,⟨(R Z1072 u86 86),(R Z5315 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6570,Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7174 u82 82) u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4606 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1274,Z5595,Z1274,Z1274⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6776 u116 116),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3227,(R Z7288 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z692,(R (R Z4868 u38 38) u102 102),Z692,Z692⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5866 u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2525 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R (R Z7509 u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1758,(R Z6186 u82 82),Z1758,Z1758⟩,⟨(R Z2776 u38 38),(R Z7052 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3704,Z7666,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R Z7717 u104 104),(R u65 Z23 65)⟩,⟨Z952,Z5099,Z952,Z952⟩,⟨(R u36 Z1822 36),Z6298,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),Z7097,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,(R (R Z4156 u38 38) u102 102),Z244,Z244⟩,⟨Z1094,(R Z5360 u86 86),Z1094,Z1094⟩,⟨Z2136,(R Z6706 u116 116),Z2136,Z2136⟩,⟨Z3124,(R (R Z7211 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z475 26),(R Z4704 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1301 26),(R (R Z5793 u38 38) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2352,Z6819,Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R Z7399 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,(R Z4901 u124 124),Z718,Z718⟩,⟨Z1497,Z5994,Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6944,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3538,(R (R Z7536 u88 88) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7767 u116 116),(R u1 Z42 1)⟩,⟨Z979,Z5187,Z979,Z979⟩,⟨(R Z1919 u102 102),Z6406,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7126,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4296 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5400 u86 86),Z1181,Z1181⟩,⟨(R u108 Z2173 108),Z6735,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3194,(R (R Z7231 u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R Z4752 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1371,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1371,Z1371⟩,⟨Z2386,(R Z6853 u116 116),Z2386,Z2386⟩,⟨(R u127 Z3292 127),Z7443,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4946 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1517 26),Z6067,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2635 113),Z6980,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R (R Z7565 u88 88) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R Z7832 u104 104),(R u65 Z117 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5245 u124 124),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2029,Z6534,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R (R Z7155 u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4468,Z366,Z366⟩,⟨Z1198,(R (R Z5477 u38 38) u102 102),Z1198,Z1198⟩,⟨(R u108 Z2223 108),(R Z6753 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3215,(R Z7256 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1400 32),Z5834,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2468,Z6888,Z2468,Z2468⟩,⟨Z3392,(R Z7491 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6147,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2731 113),(R Z7035 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3668,(R Z7636 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4064 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1078,(R Z5321 u86 86),Z1078,Z1078⟩,⟨Z2107,(R Z6590 u116 116),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R (R (R Z4614 u38 38) u102 102) u124 124),Z406,Z406⟩,⟨(R Z1283 u90 90),Z5634,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2302,Z6784,Z2302,Z2302⟩,⟨(R u63 Z3234 63),(R Z7292 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R (R Z4872 u38 38) u102 102),Z702,Z702⟩,⟨Z1447,(R Z5872 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z6907 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R Z7513 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5054 u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),(R Z6198 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2781,(R Z7079 u116 116),Z2781,Z2781⟩,⟨Z3722,Z7683,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,Z7732,(R u65 Z27 65)⟩,⟨Z966,Z5135,Z966,Z966⟩,⟨(R u36 Z1830 36),(R Z6350 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2852 127),Z7106,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4188,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1100,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1100,Z1100⟩,⟨Z2144,Z6713,Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z7215 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4718,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1305 26),(R (R Z5797 u38 38) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2360,Z6829,Z2360,Z2360⟩,⟨(R u127 Z3263 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z722,(R Z4917 u76 76),Z722,Z722⟩,⟨(R u32 Z1502 32),Z6022,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2551 49),(R Z6948 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3564,(R (R Z7548 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7781 u104 104),(R u65 Z62 65)⟩,⟨Z983,(R (R (R Z5199 u38 38) u86 86) u102 102),Z983,Z983⟩,⟨Z1977,Z6418,Z1977,Z1977⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7133,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4312 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1186,(R Z5404 u86 86),Z1186,Z1186⟩,⟨(R u108 Z2177 108),Z6740,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3198,(R Z7238 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z586,Z4769,Z586,Z586⟩,⟨Z1381,(R (R Z5813 u38 38) u102 102),Z1381,Z1381⟩,⟨(R Z2396 u102 102),(R Z6863 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3317,Z7451,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,(R Z6102 u82 82),Z1536,Z1536⟩,⟨(R u36 Z2664 36),(R Z6989 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3620,Z7577,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,Z7851,(R u65 Z128 65)⟩,⟨Z1023,(R (R Z5281 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2038,Z6547,Z2038,Z2038⟩,⟨(R u26 Z2978 26),Z7162,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z374,Z4500,Z374,Z374⟩,⟨(R u32 Z1202 32),Z5481,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2230,(R (R Z6757 u82 82) u104 104),Z2230,Z2230⟩,⟨Z3219,(R Z7263 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z659 79),(R Z4795 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5840,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u108 Z2492 108),Z6893,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3432,(R Z7500 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6162,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7040 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,Z7642,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1082,(R Z5326 u86 86),Z1082,Z1082⟩,⟨Z2112,(R Z6619 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R Z7191 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4634,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1289 26),Z5644,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2326,Z6792,Z2326,Z2326⟩,⟨(R u63 Z3239 63),Z7321,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,Z4880,Z706,Z706⟩,⟨(R Z1471 u31 31),(R Z5943 u116 116),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2533 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7518 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z887,(R Z5073 u86 86),Z887,Z887⟩,⟨(R u36 Z1773 36),(R Z6210 u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7084 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3743,Z7687,Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R Z7698 u104 104),(R u1 Z9 1)⟩,⟨Z939,(R Z5081 u86 86),Z939,Z939⟩,⟨(R Z1812 u100 100),(R Z6227 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7089 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4108 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1087,(R Z5349 u86 86),Z1087,Z1087⟩,⟨Z2121,(R Z6662 u116 116),Z2121,Z2121⟩,⟨Z3086,(R Z7200 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1294 26),(R (R Z5679 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2342,(R Z6797 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7363 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,Z4889,Z711,Z711⟩,⟨Z1483,(R Z5963 u82 82),Z1483,Z1483⟩,⟨(R u113 Z2538 113),(R Z6932 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,(R (R Z7524 u88 88) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R (R Z7751 u104 104) u116 116),(R u65 Z32 65)⟩,⟨Z972,(R (R Z5162 u38 38) u102 102),Z972,Z972⟩,⟨Z1871,(R (R Z6375 u88 88) u104 104),Z1871,Z1871⟩,⟨Z2875,Z7116,Z2875,Z2875⟩⟩,⟨⟨(R Z294 u86 86),(R Z4262 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1167,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1167,Z1167⟩,⟨Z2155,Z6725,Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z7223 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4734 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1314 26),(R (R Z5802 u38 38) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2370 u38 38),Z6838,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7427 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4934 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1510,Z6032,Z1510,Z1510⟩,⟨Z2594,(R (R Z6956 u88 88) u116 116),Z2594,Z2594⟩,⟨Z3579,(R (R Z7554 u88 88) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7795 u116 116),(R u65 Z70 65)⟩,⟨Z988,(R (R Z5206 u86 86) u124 124),Z988,Z988⟩,⟨Z2016,Z6450,Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z7141,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4352,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1191 32),(R Z5414 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2187,Z6746,Z2187,Z2187⟩,⟨Z3208,(R (R Z7245 u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R Z591 u44 44),Z4780,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1393,Z5819,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6880,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R (R Z7471 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),(R Z4986 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6122,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2700,(R Z7002 u104 104),Z2700,Z2700⟩,⟨Z3641,Z7596,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4016 u38 38) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1064,Z5307,Z1064,Z1064⟩,⟨(R u36 Z2049 36),Z6563,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3008,(R Z7171 u116 116),Z3008,Z3008⟩⟩,⟨⟨Z390,(R (R Z4600 u38 38) u102 102),Z390,Z390⟩,⟨(R u26 Z1242 26),(R Z5504 u124 124),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6763 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3224,(R (R Z7276 u82 82) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z689,Z4810,Z689,Z689⟩,⟨(R u32 Z1412 32),(R Z5860 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2515 49),Z6900,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z7505 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z788 79),(R Z5038 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R (R Z7046 u82 82) u104 104),Z2753,Z2753⟩,⟨Z3699,(R Z7657 u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7714 u104 104),(R u65 Z20 65)⟩,⟨Z949,(R (R Z5086 u86 86) u124 124),Z949,Z949⟩,⟨Z1817,Z6246,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7094 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4126 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1091,(R Z5356 u86 86),Z1091,Z1091⟩,⟨Z2133,(R Z6690 u116 116),Z2133,Z2133⟩,⟨(R Z3095 u44 44),(R (R Z7205 u82 82) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R u26 Z1298 26),(R (R Z5790 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2347,(R Z6804 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7381 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z4894,Z715,Z715⟩,⟨Z1494,Z5982,Z1494,Z1494⟩,⟨(R u49 Z2544 49),Z6937,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,(R Z7529 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,Z7758,(R u1 Z38 1)⟩,⟨Z976,Z5175,Z976,Z976⟩,⟨Z1911,(R Z6398 u88 88),Z1911,Z1911⟩,⟨Z2883,(R Z7121 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4280 u38 38) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z5396 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2165 108),Z6732,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3175,(R Z7227 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1366 u31 31),(R (R Z5806 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2380,Z6846,Z2380,Z2380⟩,⟨(R u63 Z3272 63),(R Z7437 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 Z1514 32),Z6062,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2632 113),Z6971,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7562 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7822 u104 104),(R u1 Z104 1)⟩,⟨Z996,(R Z5220 u124 124),Z996,Z996⟩,⟨(R Z2025 u104 104),Z6490,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),Z7151,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R (R Z4436 u38 38) u102 102),Z353,Z353⟩,⟨Z1195,(R (R Z5473 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u108 Z2217 108),(R (R Z6750 u82 82) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3212,(R (R Z7250 u82 82) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),(R Z4784 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1397 26),Z5828,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6884 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z7488,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R (R Z4993 u38 38) u76 76) u102 102),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6134,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7020 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,Z7629,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,⟨(R Z1074 u86 86),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6578,Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7176 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4608 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,(R (R Z5622 u38 38) u102 102),Z1277,Z1277⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6778,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3228,(R Z7289 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z693,(R (R Z4869 u38 38) u102 102),Z693,Z693⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z5867,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2526 113),(R Z6904 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7510 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6190 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2777 u38 38),(R Z7065 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3706,(R (R Z7670 u104 104) u116 116),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7729,(R u65 Z24 65)⟩,⟨Z960,(R (R Z5118 u38 38) u102 102),Z960,Z960⟩,⟨(R u36 Z1824 36),Z6302,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2847 127),Z7098,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1095,(R (R Z5361 u86 86) u124 124),Z1095,Z1095⟩,⟨Z2141,(R Z6707 u116 116),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4712,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1302 26),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2354,(R Z6822 u104 104),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z7400 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,Z4902,Z719,Z719⟩,⟨Z1499,Z5995,Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6945,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,(R Z7538 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z7776 u104 104),(R u1 Z43 1)⟩,⟨Z980,(R Z5193 u86 86),Z980,Z980⟩,⟨(R Z1920 u102 102),Z6410,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7127,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4298 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1183,(R (R Z5401 u86 86) u124 124),Z1183,Z1183⟩,⟨(R u108 Z2174 108),Z6736,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3195,(R (R Z7235 u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4759 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,(R (R Z5810 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2387,Z6854,Z2387,Z2387⟩,⟨(R u127 Z3293 127),Z7444,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4947 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1518 26),Z6079,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2636 113),Z6981,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R Z7566 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R Z7837 u116 116),(R u65 Z118 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5277 u38 38) u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2035 36),Z6535,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2961,(R Z7156 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z368,(R (R Z4478 u38 38) u102 102),Z368,Z368⟩,⟨(R u32 Z1199 32),(R (R Z5478 u38 38) u102 102),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2224 108),(R Z6754 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3216,(R Z7257 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z656 79),(R Z4791 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1401 32),(R Z5835 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2477 u44 44),Z6889,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3394,(R (R Z7494 u88 88) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6155,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2732 113),Z7036,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3670,Z7639,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4072 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1079,(R Z5323 u86 86),Z1079,Z1079⟩,⟨Z2108,(R Z6591 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z7186 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z5635,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2304,(R Z6786 u104 104),Z2304,Z2304⟩,⟨(R u63 Z3235 63),(R Z7308 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R (R Z4873 u38 38) u102 102),Z703,Z703⟩,⟨Z1452,Z5879,Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6908 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7514 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),(R Z6199 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2790,Z7081,Z2790,Z2790⟩,⟨Z3724,Z7684,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7734 u104 104),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5157 u38 38) u102 102),Z967,Z967⟩,⟨(R u36 Z1831 36),(R Z6362 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2855,Z7107,Z2855,Z2855⟩⟩,⟨⟨(R Z270 u38 38),(R Z4190 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1129,Z1129⟩,⟨Z2145,(R Z6714 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z7216 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4720,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1306 26),(R (R Z5798 u38 38) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2361,Z6830,Z2361,Z2361⟩,⟨Z3264,(R Z7409 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z723,(R Z4918 u76 76),Z723,Z723⟩,⟨(R u32 Z1503 32),Z6023,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2572 113),(R Z6949 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3566,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7783,(R u65 Z63 65)⟩,⟨Z984,(R Z5200 u86 86),Z984,Z984⟩,⟨Z1978,Z6434,Z1978,Z1978⟩,⟨Z2912,Z7136,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z4320,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1187 32),(R Z5405 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2178 108),(R Z6741 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3199,(R Z7239 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u44 44),Z4771,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1387,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1387,Z1387⟩,⟨(R Z2399 u102 102),(R (R Z6866 u104 104) u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3319,(R Z7454 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4951 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6106,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2665,Z6990,Z2665,Z2665⟩,⟨Z3632,(R Z7581 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u86 86),(R Z7852 u116 116),(R u65 Z129 65)⟩,⟨Z1025,(R (R Z5282 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2039,Z6555,Z2039,Z2039⟩,⟨(R u26 Z2981 26),(R Z7167 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z375,(R (R Z4590 u38 38) u102 102),Z375,Z375⟩,⟨Z1205,Z5489,Z1205,Z1205⟩,⟨Z2235,(R Z6758 u82 82),Z2235,Z2235⟩,⟨Z3220,(R Z7264 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),(R Z4796 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5845 u124 124),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u108 Z2493 108),(R Z6894 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3434,(R Z7501 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6163,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7041 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,Z7643,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4092 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1083,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1083,Z1083⟩,⟨Z2113,Z6626,Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R Z7192 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4636,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1290 26),Z5647,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2330,(R Z6793 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z7331,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,Z4883,Z707,Z707⟩,⟨Z1478,Z5955,Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z6915 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R (R Z7519 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z917,(R Z5075 u86 86),Z917,Z917⟩,⟨(R u36 Z1774 36),(R Z6211 u82 82),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7085 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3745,Z7688,Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28590 ok28590)
