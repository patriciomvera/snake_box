import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 954863182198259736) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 12818571324) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1098959680723779604) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 89620666875928) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7600923335263932383260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 107758515421220) (lf 16577650899) (lf 16577650899)) (node (lf 16846315739) (lf 115454224236580) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 8855274920576303972398) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 882810542271004722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105585) (lf 909828284765110320) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230805) (lf 8855139796094808195088) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 9298276008120105762874) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 111057654505546) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 7453376426261984362564) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 1135012667535654936) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438002440724053245970) (lf 882810539720867852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114405) (lf 1098959680723877908) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720901) (lf 878304192388087836) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 9150666010240467468316) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 134148203995172) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 990899676335603748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295408787) (lf 1116999922857476160) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 9150512897748741242926) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 945860937456959544) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 936857579513495600) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 7084387473004291375120) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 9298113881832055013440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 1062964973599031378) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 9003002008747719229510) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 1135024762163740696) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158341) (lf 81370236092436) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 1098959680723976212) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 864783498371137576) (lf 13892722831) (lf 13892722831)) (node (lf 16443138197) (lf 7084387486198430908456) (lf 16443138197) (lf 16443138197)) (node (lf 68725718556701) (lf 1098983323579875366) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 828753594659766310) (lf 1056879) (lf 1056879))) (node (node (lf 1261025489527685140) (lf 963883583041880142) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9224227823600260169882) (lf 8855301946572114755638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 891820484734795844) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 990893079265771576) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 180325276237892) (lf 138552693194836) (lf 180325276237892) (lf 180325276237892)) (node (lf 62129722695729) (lf 6789068428839538032652) (lf 62129722695729) (lf 62129722695729)) (lf 3260747))) (node (node (node (lf 92368641507460) (lf 3539327) (lf 92368641507460) (lf 92368641507460)) (node (lf 26941189349391) (lf 7822203199355556839452) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319253) (lf 105013293416468) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 1098959680724336660) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956877) (lf 1080971124630487086) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 136350717116456) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 107758515421232) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 8117477210822571278374) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 1135043456478969976) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 7600923351756606799930) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 936857586962661446) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 936849884542795832) (lf 3424553) (lf 3424553))) (node (node (lf 1368227) (lf 1134992876326060056) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 9298276019115222040654) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 990868890009862156) (lf 140753663525072) (lf 140753663525072)) (lf 3342675)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 1135007169977434136) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 12818645087) (lf 7583965201) (lf 7583965201)) (node (lf 66528306159701) (lf 7748380189865518874644) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624500363) (lf 1335320) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622097) (lf 113260167282716) (lf 35737416622097) (lf 35737416622097)) (node (lf 16577650839) (lf 111057050353700) (lf 16577650839) (lf 16577650839)) (node (lf 16846119099) (lf 101159096746020) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617518104) (lf 7600923345159537033262) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876163) (lf 936846585403932722) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 107756703416368) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 95667175669776) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 119859653066816) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 945870283775557712) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211577) (lf 936856481612562500) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 14630469656) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 909832137485139980) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549845) (lf 7748461254658811691028) (lf 16980549845) (lf 16980549845))) (node (node (lf 702640716170477700) (lf 10469531676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 6862972514117985091624) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 860288695038050342) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 990900775847247908) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 954848892909928580) (lf 14228414548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 8855401021365870575662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 107758515421244) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 990906273405468720) (lf 3277077) (lf 3277077))) (node (node (lf 778255) (lf 7600923328666862616592) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 9298239982621621616704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 120959097700444) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 8117513262709334491216) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 1135039055815114776) (lf 15771984011) (lf 15771984011)) (node (lf 51132995510293) (lf 81370236190740) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 882786897804951572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 981877088682983464) (lf 13892706439) (lf 13892706439)) (node (lf 134152768077972) (lf 105564391079976) (lf 134152768077972) (lf 134152768077972)) (node (lf 1567320846287716380) (lf 882798991828877354) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 936839987327270950) (lf 974959) (lf 974959))) (node (node (lf 1261038684137005076) (lf 1135020368882270286) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 68723839311901) (lf 116560447045686) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 936856481008582724) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 7453367412465659838520) (lf 3408159) (lf 3408159))) (node (node (lf 4362346521) (lf 9298086833846011674640) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 138552827412566) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991999184944) (lf 76969035464716) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3440975))) (node (node (node (lf 11275468934) (lf 878287698908119056) (lf 11275468934) (lf 11275468934)) (node (lf 61026049810471) (lf 9297942725255005323292) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443416773) (lf 1098983322371915796) (lf 16443416773) (lf 16443416773)) (node (lf 16712114361) (lf 91263491948580) (lf 16712114361) (lf 16712114361))) (node (node (lf 14026940557) (lf 878304194132918326) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 9298113868637915480104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105565) (lf 114362027737136) (lf 2105565) (lf 2105565)) (node (lf 8658067569) (lf 936839988938145830) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 837748699420622864) (lf 1286173) (lf 1286173)) (node (lf 35738221944865) (lf 9298023806540972556346) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315742763) (lf 990900782491205702) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 891820483057057852) (lf 3309867) (lf 3309867))) (node (node (lf 1315106069458231330) (lf 11274616856) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967755) (lf 9150566962934502342742) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 8117396131735627300876) (lf 7852679219) (lf 7852679219)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1080966172666970136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132505178595473) (lf 105012755988492) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724918087124272316500) (lf 828743699055116308) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9887580933094851559428) (lf 136352529055768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446953) (lf 131951865233436) (lf 62126769446953) (lf 62126769446953)) (node (lf 2040021) (lf 115455096930340) (lf 2040021) (lf 2040021)) (node (lf 70926889492573) (lf 101162049536036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944596496403) (lf 1135009371618508858) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622839) (lf 9298023799943902789678) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 97863514972210) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 120952453562416) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 8855220860888101011472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 7822347334334842257472) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 114356189388880) (lf 16980484331) (lf 16980484331)) (node (lf 3506491) (lf 9002956971651933814852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 2483134469) (lf 2483134469)) (node (lf 12416524455) (lf 954876376337989656) (lf 12416524455) (lf 12416524455)) (node (lf 8043744303020015894674) (lf 990896930777956364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 882786895388966932) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154255887) (lf 954852741669879836) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 9150368779262130241576) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 891803992060379174) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139104664527069) (lf 114356189265956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 7084387493895012302902) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 114362027737148) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 990907372917112880) (lf 3408153) (lf 3408153))) (node (node (lf 1319055) (lf 8855301925681393827856) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 119860592590926) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 1098999268176199772) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 1098992666073170000) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 1392780) (lf 92369446043676) (lf 1392780) (lf 1392780)) (node (lf 14832804051) (lf 882786897200971796) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 9002902902068126203924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361898509) (lf 878304193596047406) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796967) (lf 8855301938875533361192) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 990896932791222314) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 828753597881057318) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1080981571400237142) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265465884) (lf 138550679928886) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1108016365720617126) (lf 990899676537126980) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178789) (lf 9002893914660080746552) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 9298239956233342550032) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 138554572243056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279994892218925104) (lf 76972793561100) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3211601))) (node (node (node (lf 2885787659) (lf 864780748316999696) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 7822239228152575868956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 105014769303588) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 91266444738596) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 927848737836482614) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2105505) (lf 120959097602096) (lf 2105505) (lf 2105505)) (node (lf 8657969217) (lf 828755793951522858) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 963849490866044944) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 136351925076026) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 1062958376529264710) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 936857579513495612) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 1116985074618007576) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 9150666044325327929434) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 882782499758440460) (lf 16577896691) (lf 16577896691)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 954868679756480536) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033618231379) (lf 76972189679628) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 936830091722620948) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1206980094371930116) (lf 878297595318222876) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11216124835161333678120) (lf 8855392004271011168284) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 51133398278171) (lf 6980100132) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 6979813412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981044251920580612) (lf 13087801408) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 119858445107246) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 891817741928415288) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 945863679390810160) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 100065222246416) (lf 270359) (lf 270359)) (node (lf 125908377182341) (lf 9298086860234290741312) (lf 125908377182341) (lf 125908377182341)) (node (lf 1135039063399416036) (lf 990907379560972370) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 8117504250012521594950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 1135020364117164056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1744981) (lf 1062954524816015372) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 945837291111677972) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 7600878305864728363048) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 945860936248999974) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 765703199339659302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642887) (lf 16644595832) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 9297996782744185028662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676933) (lf 6980100156) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 134148204068912) (lf 3522841) (lf 3522841))) (node (node (lf 1564827) (lf 116557896908816) (lf 1564827) (lf 1564827)) (node (lf 5436399685) (lf 117661971955796) (lf 5436399685) (lf 5436399685)) (node (lf 16040714415) (lf 134148204068959) (lf 16040714415) (lf 16040714415)) (lf 3490121))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 15839084684) (lf 6862972507520915324956) (lf 15839084684) (lf 15839084684)) (node (lf 121510330785989) (lf 936853735786283028) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872496543863466164280) (lf 8117513229723985657876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035389090457605750796) (lf 927848737299611694) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855654) (lf 116559507521576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 105015306240048) (lf 14832803997) (lf 14832803997)) (node (lf 2056439) (lf 882796793409601574) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 1080983770423492698) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 8855419040162426601526) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 1062957271447494724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 8117459206319666413624) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 10469212184) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 8043744299713359953998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541484) (lf 76969840869388) (lf 140753663541484) (lf 140753663541484)) (lf 3195219))) (node (node (node (lf 9597722763) (lf 963877532305375248) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 7822257242551085383708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996332616565440534) (lf 105015708942372) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599027) (lf 107756703318052) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 981891933365026870) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 8855256906177794457646) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 129749620613168) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 882803388063301680) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 1134986279256260624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922744) (lf 8855419042361449857082) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943787) (lf 936859779543466058) (lf 16040943787) (lf 16040943787)) (node (lf 3195187) (lf 945870276460675132) (lf 3195187) (lf 3195187))) (node (node (lf 88859811120685952419553314) (lf 1080959575597105176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 936862535504150670) (lf 105013293342740) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880275) (lf 882786895388770324) (lf 16577880275) (lf 16577880275)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 981884780365135896) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965263) (lf 107764958093380) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 747678905225494548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 107214597963800) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622121) (lf 7822284264148849655836) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134423) (lf 108864469516324) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 120952453464100) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 9150422825756193669166) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 882803389875388466) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 936849882931986480) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230797) (lf 92368640737296) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 113262583201856) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 1062960575552520266) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 7748524331441874059332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 13825064984) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 882782499154460684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114389) (lf 828743699323617300) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731940485) (lf 864780749122306076) (lf 9731940485) (lf 9731940485)) (node (lf 11289668611578869858322) (lf 9298239962830412316700) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439131) (lf 860280998456541222) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 107759119400996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312389) (lf 1135012670153392192) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 9298086850338686091310) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 105015709335608) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 990900775847247920) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 102264245534736) (lf 778267) (lf 778267)) (node (lf 1026937276495052932) (lf 8043744292016778559552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584210991) (lf 1062964968028889170) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 1098987168515031110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 1080983764853276696) (lf 15772016811) (lf 15772016811)) (node (lf 46734814781461) (lf 860278798225293332) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7305793440084505690132) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 878307491728326696) (lf 11745222795) (lf 11745222795)) (node (lf 16443187349) (lf 102265856147496) (lf 16443187349) (lf 16443187349)) (node (lf 1567320846287716436) (lf 93464864096298) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1056863) (lf 91263492030502) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 981897981551394894) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 9150449851752004452406) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 909834889686761540) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 101162049568824) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 138548129792016) (lf 2214830097) (lf 2214830097)) (node (lf 180326886932550) (lf 119861129461846) (lf 180326886932550) (lf 180326886932550)) (node (lf 62129722499121) (lf 7748299120674179547148) (lf 62129722499121) (lf 62129722499121)) (lf 3293515))) (node (node (node (lf 9664774276) (lf 131954482479139) (lf 9664774276) (lf 9664774276)) (node (lf 61026184060971) (lf 8043564128240474112028) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832804037) (lf 81370840555540) (lf 14832804037) (lf 14832804037)) (node (lf 16712130745) (lf 9003074038853966594068) (lf 16712130745) (lf 16712130745))) (node (node (lf 114908697059469) (lf 1116988376039227438) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 138549740404776) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 108864469516336) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 909818391173873702) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 702640708586242064) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 7822284280641524072506) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 936857580520210502) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 9002947957855609290808) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 783718697226534936) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 8043744303011894837332) (lf 61028197523471) (lf 61028197523471)) (node (lf 1990771) (lf 76972793659404) (lf 1990771) (lf 1990771)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 864793387331960856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884099088) (lf 129755190755423) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727597867093) (lf 9002758786880050085908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7453250302387237781643) (lf 1597464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 116558702215196) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 114362027737124) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298289549712696230074) (lf 882806686598234148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242404392) (lf 7822284274044454305838) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876131) (lf 945860937054306354) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 111055640952880) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 7600842263873569800208) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 945870277333106768) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 9002947964452679057476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 16107044888) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092909203) (lf 936825694683004940) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443547861) (lf 8117396136133673811988) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 7084333443002902364200) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855771) (lf 105014501015590) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 108858631045156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9150666020136072118318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 108864469516348) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 114356189265968) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 7822284257551779889168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 9298276011418640646208) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 120953259155548) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 8707854109065387671632) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3219847) (lf 1171591) (lf 1171591)) (node (lf 102816082649227) (lf 6420223628153316507676) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 860285395295158292) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 981891932425502760) (lf 13892968591) (lf 13892968591)) (node (lf 16376021140) (lf 7600923341861002149928) (lf 16376021140) (lf 16376021140)) (node (lf 14832853205) (lf 891817740988891178) (lf 14832853205) (lf 14832853205)) (node (lf 974943) (lf 91266444820518) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 963886881576763476) (lf 1269787) (lf 1269787)) (node (lf 1423172670715281436) (lf 117659958689846) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16577781959) (lf 945863686705791044) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 7674728341350577111096) (lf 3440927) (lf 3440927))) (node (node (lf 4362346513) (lf 8855391997673941401616) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 131956025983066) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225344864161882050265136) (lf 828739301008506892) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3457359))) (node (node (node (lf 11275468932) (lf 878297594512916496) (lf 11275468932) (lf 11275468932)) (node (lf 91276186993368266130636814) (lf 6863008536317934354460) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295802005) (lf 1098959680724262932) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 882796790993436708) (lf 17249018041) (lf 17249018041))) (node (node (lf 114909770817677) (lf 864791194952532022) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 8855401018067335692328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810593) (lf 114355585286192) (lf 1810593) (lf 1810593)) (node (lf 8658067521) (lf 8707800042780114944038) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025429) (lf 864770297587499024) (lf 33537051025429) (lf 33537051025429)) (node (lf 70922862567473) (lf 116560715481146) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449960523) (lf 990900776048754758) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 936856480001851452) (lf 3359023) (lf 3359023))) (node (node (lf 10773348921001831055364) (lf 927833887449874456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 9298140915524447191126) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 936825693676208140) (lf 7986896947) (lf 7986896947)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1116994970222805016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948497) (lf 76972189581324) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781798484) (lf 81367887380500) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1206973497100812292) (lf 138549404860440) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695639569) (lf 136349911810076) (lf 62125695639569) (lf 62125695639569)) (node (lf 16644751572) (lf 120959097602084) (lf 16644751572) (lf 16644751572)) (node (lf 70926889492541) (lf 107756703416356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15944596496389) (lf 12885426211) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288719529) (lf 113261375242286) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892515) (lf 1062954527366152242) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 6979813424) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 9150368766067990708240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 7896134310629814681664) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 1062963874087403600) (lf 16175177957) (lf 16175177957)) (node (lf 3522875) (lf 990899677141106756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 12349415590) (lf 963883575726948376) (lf 12349415590) (lf 12349415590)) (node (lf 8929188018558074372242) (lf 990868890211549196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 891794094777925652) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 963859940924637212) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 9297942731852075089960) (lf 16308986035) (lf 16308986035)) (node (lf 1126020867820241050) (lf 909832139229970470) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131228) (lf 990907372917112868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 102266795671606) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 115461539381308) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1098993765584617520) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 9150449830861283524624) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 131955220676686) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 129755190755432) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 9003002015344788996178) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 1933482) (lf 7822176177757792567324) (lf 1933482) (lf 1933482)) (node (lf 14295916741) (lf 891817739512496148) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515496) (lf 9002920916466635718676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44532435656717) (lf 878307492130979886) (lf 44532435656717) (lf 44532435656717)) (node (lf 65424767508531) (lf 9150449844055423057960) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733455517) (lf 105014769811498) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105591) (lf 882796790993616934) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 1135024766928781398) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 7822347328837284118582) (lf 1564735) (lf 1564735)) (node (lf 8121032807) (lf 107764958167108) (lf 8121032807) (lf 8121032807)) (node (lf 3195173) (lf 7453376419664914595896) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 783712100156669976) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 138555109113976) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107217) (lf 7231871351402665394188) (lf 132507192107217) (lf 132507192107217)) (lf 3260753))) (node (node (node (lf 5033271307) (lf 878307490117713936) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 8043600157037493141532) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 12818186276) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 97859890708516) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 954870335600754742) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 6863008546213539004462) (lf 1515577) (lf 1515577)) (node (lf 140752254009504) (lf 120952655151152) (lf 140752254009504) (lf 140752254009504)) (node (lf 17249050873) (lf 7231952432688632627242) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 981863889643962384) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 138550948364346) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726091) (lf 1062958370959122502) (lf 15906726091) (lf 15906726091)) (node (lf 3244337) (lf 945864778902454332) (lf 3244337) (lf 3244337))) (node (node (lf 30239724216359) (lf 864786790262095896) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717199) (lf 9298239996915272777818) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 891789699013197836) (lf 16846332147) (lf 16846332147)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 981890277923356696) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026216531) (lf 860285394758287372) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 945837291111579668) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720907) (lf 819744752848519196) (lf 86321394720907) (lf 86321394720907)) (node (lf 11216124826914795094032) (lf 9298113862040845713436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 129755190755364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 891820483057057828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182981046450943836164) (lf 954868679756505152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622825) (lf 131953073193006) (lf 16711622825) (lf 16711622825)) (node (lf 1990851) (lf 891813887665029176) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 990899676335603760) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 8043600150440423374864) (lf 270351) (lf 270351)) (node (lf 125358554259650) (lf 8043735284817523802176) (lf 125358554259650) (lf 125358554259650)) (node (lf 1957999) (lf 990907373118521426) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 8707800060372300988486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 10994736874783047434250) (lf 981901273039798296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 1062926485121916940) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 990873288056471572) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 1116982328255512604) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 8043600163634562908200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 990896932522786854) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703836) (lf 765703200144965670) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429905047) (lf 16912769148) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 105565330604086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443547845) (lf 129755190755388) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 936846584397135922) (lf 3277083) (lf 3277083))) (node (node (lf 1237135) (lf 117657408552976) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 119860995244116) (lf 7047012421) (lf 7047012421)) (node (lf 8855513644349823500462) (lf 1099008064269221996) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539273))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 1933452) (lf 7084333436405832597532) (lf 1933452) (lf 1933452)) (node (lf 134705007206611) (lf 936830092729516052) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259417144) (lf 945837292588253204) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82209907429036952849072140) (lf 954870335063883822) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 117659019165736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 105015708942384) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 9002893904764476096550) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 9150666024534118629430) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 1098986074036666436) (lf 7584161833) (lf 7584161833)) (node (lf 3326245) (lf 891813888269008952) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 927827290380009496) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 9298122896727891165262) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507124990160) (lf 882782497342357516) (lf 132507124990160) (lf 132507124990160)) (lf 3227987))) (node (node (node (lf 10403029131) (lf 981891930814890000) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 8855274910680699322396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 12818284580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 108856349163556) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 1080971125167358006) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 7084387489496965791790) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 134153237332016) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 936846584397054000) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 6862891436130552741904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 9150566947541339553850) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 990906273405468732) (lf 3227955) (lf 3227955))) (node (node (lf 88859811084653856798556166) (lf 837769590141796376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071971074416656526) (lf 105014501302310) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880243) (lf 945837291111481364) (lf 16577880243) (lf 16577880243)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 286725) (lf 286725)) (node (lf 100616656707719) (lf 1080963973643681816) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 115461539487826) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 747678906030800916) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 102265520603160) (lf 11476885643) (lf 11476885643)) (node (lf 26941189333009) (lf 8855301932278463594524) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 108858027065380) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 6979715108) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 864793393975787578) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9297996778346138517550) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 891817741525762098) (lf 1925349) (lf 1925349)) (node (lf 2105537) (lf 101162049536048) (lf 2105537) (lf 2105537))) (node (node (lf 88521223348365) (lf 6715398548333900709904) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 1062960569982378058) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 14227767320) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461525) (lf 7231952420594004721684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537279629) (lf 10469269532) (lf 10537279629) (lf 10537279629)) (node (lf 11289920815357227327522) (lf 9298275991627431346204) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139083) (lf 105014500917286) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 936857579513495588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14295474325) (lf 1135012667535679552) (lf 14295474325) (lf 14295474325)) (node (lf 67624059232307) (lf 8855392014166615818286) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852597349) (lf 1098983324787834936) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 108858631045168) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 8855274904083629555728) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 1098993770618060882) (lf 7449960495) (lf 7449960495)) (node (lf 3522881) (lf 8117504252211544850506) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 1135026961187029016) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158293) (lf 860280997248581652) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 7748515297854340235284) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 11275624488) (lf 13892706443) (lf 13892706443)) (node (lf 12349489300) (lf 7822257249148155150376) (lf 12349489300) (lf 12349489300)) (node (lf 1567303803656110108) (lf 105014769451050) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1007735) (lf 882796790993518630) (lf 1007735) (lf 1007735))) (node (node (lf 1261038683667218452) (lf 1080977173353726030) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311931) (lf 9298023804341949300790) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1062950674377441336) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 8855364976076177129488) (lf 4362346525) (lf 4362346525)) (node (lf 180326886932548) (lf 131955757547606) (lf 180326886932548) (lf 180326886932548)) (node (lf 62129454063665) (lf 9002677717688710758412) (lf 62129454063665) (lf 62129454063665)) (lf 3342667))) (node (node (node (lf 92368641507460) (lf 89619861536784) (lf 92368641507460) (lf 92368641507460)) (node (lf 26941189316623) (lf 8855220867485170778140) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482325) (lf 1062954525352886292) (lf 16443482325) (lf 16443482325)) (node (lf 17249018101) (lf 91262686642212) (lf 17249018101) (lf 17249018101))) (node (node (lf 14026940559) (lf 1135014320159031342) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 8043708250025619996712) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 108858027065392) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 8707773021182350671910) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698373275) (lf 783705503086870544) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 945864786217418822) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 9002956965054864048184) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 819747494782369816) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 8855419056655101018196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 828739301277106188) (lf 7986913395) (lf 7986913395)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 12482723864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174948559) (lf 860268902083624972) (lf 16174948559) (lf 16174948559)) (node (lf 66528306045013) (lf 765693304540315668) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1155085) (lf 131954482479128) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 117658213859356) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761493) (lf 114355585286180) (lf 1761493) (lf 1761493)) (node (lf 2072701) (lf 891813885987192868) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7896071250339426730030) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 990896933328093234) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 114354578489392) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 7822203192758487072784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868452) (lf 990906273606893648) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391803) (lf 8117513256112264724548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848227366) (lf 16643981336) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 133605361344659) (lf 945860934504169484) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 828743702276407316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140973579) (lf 927831143905607708) (lf 1140973579) (lf 1140973579)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 138003407790235) (lf 882810541465698342) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 111057654333476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691192343) (lf 14362632278) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 9298239972726016966702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 111063492804668) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 1062963868517138480) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 7896071233846752313360) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 116562057658446) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 1062970471157170268) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 9003002014245277368400) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 6862945485923151052828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 105013293056020) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 7748524305053594992660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 1135014319756378152) (lf 1187857) (lf 1187857)) (node (lf 16376070292) (lf 7822284270745919422504) (lf 16376070292) (lf 16376070292)) (node (lf 16980353243) (lf 936853737262678058) (lf 16980353243) (lf 16980353243)) (node (lf 909407) (lf 1098969576328527910) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 1080980471888609364) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656265465914) (lf 131953610063926) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577781927) (lf 945863680263340100) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 7748515317645549535288) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 8855401004873196158992) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 136354072559706) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991998988336) (lf 882782497342259212) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3490127))) (node (node (node (lf 1138699) (lf 878301992559493136) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 7084369465202851627036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443416725) (lf 105014500835364) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284664) (lf 909818389160312868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14027071633) (lf 878307492667850806) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 8855419032465845207080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2105553) (lf 115461539381296) (lf 2105553) (lf 2105553)) (node (lf 8658034801) (lf 9002956955159259398182) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477269) (lf 9663873040) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862534705) (lf 117660227125306) (lf 70922862534705) (lf 70922862534705)) (node (lf 7181262891) (lf 108864469794886) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 990899676335603772) (lf 3440943) (lf 3440943))) (node (node (lf 10773348921001831055364) (lf 981877083783626776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 9298239994716249522262) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332403) (lf 7305793435686459179020) (lf 8255332403) (lf 8255332403)) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1135009369000722456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422773392) (lf 860278797688422412) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028083) (lf 882786895388868628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206980094371930122) (lf 756694358065217564) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62126769446929) (lf 138548935098396) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 120952655151140) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 114354578489380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 12886237248) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 116559910174766) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 101161445589048) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 891820483057057840) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 9297942718657935556624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704818693) (lf 8043708263219759530048) (lf 5704818693) (lf 5704818693)) (node (lf 16980517101) (lf 1062963868517261392) (lf 16980517101) (lf 16980517101)) (node (lf 3178813) (lf 9003002007648207601732) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 981897974504865816) (lf 1400875) (lf 1400875)) (node (lf 8929206032956583854226) (lf 105012756545548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 909808493555843092) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 963877533110681628) (lf 3154239499) (lf 3154239499)) (node (lf 16308920467) (lf 7084369471799921393704) (lf 16308920467) (lf 16308920467)) (node (lf 1126020867820175514) (lf 936853736994242598) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153060609606975724) (lf 120953259130916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642899) (lf 16107462768) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 7822257256844736544822) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 120959097602108) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 120953259130928) (lf 3473689) (lf 3473689))) (node (node (lf 1269911) (lf 9298023783451228373008) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 136353267253326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 129749620686943) (lf 16040911055) (lf 16040911055)) (node (lf 3424585) (lf 1098993765584797778) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 15839084684) (lf 8855193845887406506012) (lf 15839084684) (lf 15839084684)) (node (lf 16443416787) (lf 891794096455729172) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950943288) (lf 8117504222524730900500) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44533509398541) (lf 11678277678) (lf 44533509398541) (lf 44533509398541)) (node (lf 30239992635415) (lf 9298023796645367906344) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 93465468461098) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 7453367402570055188518) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1080983764853276707) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 9150539923744552026166) (lf 532543) (lf 532543)) (node (lf 8121032805) (lf 107759119622212) (lf 8121032805) (lf 8121032805)) (node (lf 3227941) (lf 7674737348549831868472) (lf 3227941) (lf 3227941))) (node (node (lf 1319057) (lf 837755296490422296) (lf 1319057) (lf 1319057)) (node (lf 120410416439435) (lf 7896161339924160348238) (lf 120410416439435) (lf 120410416439435)) (node (lf 141303419347153) (lf 747674510937079820) (lf 141303419347153) (lf 141303419347153)) (lf 3293521))) (node (node (node (lf 2885902347) (lf 13087408144) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 7084387479601361141788) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 6375735332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255266907) (lf 101158828245028) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570207763) (lf 963877534855512118) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 7084369475098456277038) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 12818645040) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 7674674290458467172394) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 1080943082922508304) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 9298113878533520130106) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726059) (lf 1098987173548294214) (lf 15906726059) (lf 15906726059)) (node (lf 3326257) (lf 108858631045180) (lf 3326257) (lf 3326257))) (node (node (lf 30239724199943) (lf 11677319192) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532684431) (lf 9298276037806919712880) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 81367081975828) (lf 16443662547) (lf 16443662547)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1080969471201902616) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 860288693293219852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662549) (lf 990873288056373268) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731940491) (lf 878301993364799516) (lf 9731940491) (lf 9731940491)) (node (lf 11216124835161333628944) (lf 8043744272225569259548) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 104576584825608357357895706) (lf 129749620613156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 936856480001851428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537312403) (lf 1080971125838446656) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184553) (lf 136351119769646) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990819) (lf 936853738202202168) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 107759119401008) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 8855256889685120040976) (lf 778273) (lf 778273)) (node (lf 116561454579844) (lf 8855392024062220468288) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211051) (lf 115461539561554) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 9002947965552190685254) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 10994736881380117200906) (lf 1117009263874179096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045651) (lf 1098983321835044876) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 81370840268820) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 9731956871) (lf 9731956871)) (node (lf 12416606357) (lf 8855256902879259574312) (lf 12416606357) (lf 12416606357)) (node (lf 51133398294557) (lf 105014501376038) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204256988) (lf 7453250308979743342630) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 963870385950048390) (lf 16913031292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 7822284278442500816950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134156258156740) (lf 134153237332028) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375389) (lf 882806686598266936) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 119856431841296) (lf 1564815) (lf 1564815)) (node (lf 7047094343) (lf 131955623329876) (lf 7047094343) (lf 7047094343)) (node (lf 1974385) (lf 1099008059235991647) (lf 1974385) (lf 1974385)) (lf 3162443))) (node (node (node (lf 11342585991) (lf 3441023) (lf 11342585991) (lf 11342585991)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 945837291984273428) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710125199416) (lf 9002956945263654748180) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035389090458612408334) (lf 963877534318641198) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 93696104730989123407757334) (lf 119858042454056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053717661) (lf 12818284592) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056383) (lf 891803992664358950) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1117024659922944112) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 9298276005921082507318) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 1098986069003329604) (lf 8121032745) (lf 8121032745)) (node (lf 3162407) (lf 909828286778523704) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 954848888546885656) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 9150566958536455831630) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731837136) (lf 891789696731316236) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3277139))) (node (node (node (lf 11476770955) (lf 1080971122617221136) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 9150422815860589019164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 6375833636) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 111055640854564) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 1116992774085738550) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 102266258800686) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 134148203995184) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 882806686598234160) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 7084252365015470014480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 9150666026733141884986) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250155) (lf 990902975072010314) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 114356189265980) (lf 3277107) (lf 3277107))) (node (node (lf 88859811120682653817520134) (lf 864791188308672536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071971074416623758) (lf 105015306608690) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846315731) (lf 990873288056274964) (lf 16846315731) (lf 16846315731)) (lf 3178845))))) (node (node (node (node (node (lf 90119) (lf 3342685) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 1116992771199516696) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 120959097626716) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 7231871355800711905300) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 107215269134360) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 9150449837458353291292) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 111063492804644) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 134148203610148) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 105564793733166) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 936853737799548978) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1062950674377408560) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 7084333429808762830864) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 1098989372571549770) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506487) (lf 8117504248913009967172) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 14362001432) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410819158163) (lf 891789698409218060) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549861) (lf 7305739396888977145876) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537246853) (lf 10940022812) (lf 10537246853) (lf 10537246853)) (node (lf 11289920813158002606098) (lf 6715398561528040243240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 860285396503117862) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 945864778902454308) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14295408773) (lf 13826023502) (lf 14295408773) (lf 14295408773)) (node (lf 94902964506261946789871642) (lf 9298113871936450363438) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 107764957872188) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 945870276460675120) (lf 3178773) (lf 3178773))) (node (node (lf 778263) (lf 105562780467216) (lf 778263) (lf 778263)) (node (lf 5839118407) (lf 9150666030031676768320) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 1098993765584724050) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 936859780147445834) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 15772115115) (lf 1117024657037197336) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045637) (lf 105013292957716) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 8117450179329202356244) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 13087604776) (lf 11745222791) (lf 11745222791)) (node (lf 16376070322) (lf 9297996775047603634216) (lf 16376070322) (lf 16376070322)) (node (lf 12839492372788973043740) (lf 882810541734133802) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007711) (lf 909818389160394790) (lf 1007711) (lf 1007711))) (node (node (lf 1261038684137005078) (lf 1135020366734786638) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 68723570860061) (lf 113261912113206) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 936856487451033668) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7305793459875714990136) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 9150512881256066826256) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991999184976) (lf 747674506507878412) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3359055))) (node (node (node (lf 11275387012) (lf 107212047581200) (lf 11275387012) (lf 11275387012)) (node (lf 25841409253391) (lf 9150368772665060474908) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832803989) (lf 1062930883168428052) (lf 14832803989) (lf 14832803989)) (node (lf 141303956283577) (lf 828753594659684388) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715085) (lf 837769597188259894) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 7896161319033439420456) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810641) (lf 111057050353712) (lf 1810641) (lf 1810641)) (node (lf 8658067577) (lf 9002920926362240368678) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 819734300642705424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222010417) (lf 9150449853951027707962) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742795) (lf 945864779774967878) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 9003002001051137835064) (lf 3260715) (lf 3260715))) (node (node (lf 1315073083908046852) (lf 864783491727163416) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300615) (lf 9150566961834990714964) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 7231952416195958210572) (lf 7852679251) (lf 7852679251)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 981886979388424216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027448465) (lf 666609717040283660) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250681444) (lf 9002776801278559600660) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887580933094851559428) (lf 136350381572120) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 119857237147676) (lf 35737416572945) (lf 35737416572945)) (node (lf 2040023) (lf 115461539381284) (lf 2040023) (lf 2040023)) (node (lf 68727732019261) (lf 936849882931986468) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1220629) (lf 1116994973108994106) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 9150449847353957941294) (lf 12416639145) (lf 12416639145)) (node (lf 1990887) (lf 105015306682418) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 115454224334896) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 7895990169053459496976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 114362027933776) (lf 16175177963) (lf 16175177963)) (node (lf 3440955) (lf 945863680867319876) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786848227364) (lf 16912449560) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8929206034056162730178) (lf 945832893937762316) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 9002839851673342902292) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 927848736091652124) (lf 1140973575) (lf 1140973575)) (node (lf 16308953267) (lf 7895990182247599030312) (lf 16308953267) (lf 16308953267)) (node (lf 1126020867820241098) (lf 882796792805621798) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224653533) (lf 990906273405468708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124557991190806554) (lf 9298276001523035996206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693605) (lf 111057050353724) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 1098992666072973360) (lf 3375385) (lf 3375385))) (node (node (lf 1319063) (lf 8043645186436697161744) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 117661569302606) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194287) (lf 1062970465587028060) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 1062963868517335120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 15906201741) (lf 7084306414808068325404) (lf 15906201741) (lf 15906201741)) (node (lf 12544308438262509879316) (lf 882810540257738772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926621122665) (lf 891794097059708948) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 26939175854093) (lf 878301994572759086) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 7896071247040891846696) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 945860936517435434) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 7453286337776762372134) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656064114716) (lf 136351656640566) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15503777959) (lf 990899682979577924) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 882806689014251576) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 9150666003643397701648) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 136355548954736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991730552880) (lf 936825693676011532) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178833))) (node (node (node (lf 1006739467) (lf 837759150552727568) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 91265840758820) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 936839987327189028) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233932) (lf 13087719478) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 9150666016837537234984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1712289) (lf 115455096930352) (lf 1712289) (lf 1712289)) (node (lf 8658034753) (lf 828755793683021866) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 927820693310210064) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241712) (lf 131953878499386) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 108858631249990) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 107759119401020) (lf 3506479) (lf 3506479))) (node (node (lf 1315106069256880132) (lf 1080956277062172696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 9298276023513268551766) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7674728317161321299980) (lf 7718199347) (lf 7718199347)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 12885426200) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 860280996711710732) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 891794094777827348) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206980094170578948) (lf 878294296783290396) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11215908654132681310224) (lf 7896134290838605381660) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278219) (lf 12818645028) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 120952453562404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 12885450816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526441) (lf 117659421818926) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 882810542673657912) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 936856480001851440) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489035404) (lf 7084369458605781860368) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 9150512907644345892928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484325) (lf 1098992671106433104) (lf 16980484325) (lf 16980484325)) (node (lf 3277117) (lf 1098986069003403332) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 1080977167783411736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 76972794044428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 936830091722719252) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239495) (lf 981874339434151964) (lf 3154239495) (lf 3154239495)) (node (lf 133602945163411) (lf 100066832859176) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126020317460381850) (lf 936839988334166054) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975708) (lf 134148204068900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 9150422830154240180278) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443613413) (lf 12818645052) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 1098999263142838320) (lf 3490073) (lf 3490073))) (node (node (lf 1269903) (lf 113259361976336) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 138552290541646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 134153237332072) (lf 16040911023) (lf 16040911023)) (node (lf 3457353) (lf 1098999263142936668) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 15839084684) (lf 9297915703657241051164) (lf 15839084684) (lf 15839084684)) (node (lf 14295916693) (lf 909808494965243924) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 9002947938064399990804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389081661512728588) (lf 13087653934) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93694038668630720082395158) (lf 113260972589096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353237) (lf 1098983323848310826) (lf 16980353237) (lf 16980353237)) (node (lf 2105535) (lf 7748515307749944885286) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1080983764853276739) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 9298113876334496874550) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 1062957277017636932) (lf 8121098345) (lf 8121098345)) (node (lf 3260709) (lf 7748524324844804292664) (lf 3260709) (lf 3260709))) (node (node (lf 1581217) (lf 864776894657298456) (lf 1581217) (lf 1581217)) (node (lf 1053962173398212802) (lf 8043735292514105196622) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731837136) (lf 828739301008605196) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3162451))) (node (node (node (lf 5033517067) (lf 927848735286345744) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 102265050841116) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 105015306240036) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 4026925092) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 981884785264377910) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558553) (lf 100067235512366) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 6980100144) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 828755796904312874) (lf 2105597) (lf 2105597))) (node (node (lf 85835946946058649289785356) (lf 1116971880478343184) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115624272032) (lf 8043744288718243676218) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943819) (lf 1098987168514957382) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 936859778536783932) (lf 3162419) (lf 3162419))) (node (node (lf 56628540203047) (lf 927837185984806936) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071971074416656582) (lf 105012756471820) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443662515) (lf 81367887282196) (lf 16443662515) (lf 16443662515)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 1116998268757737496) (lf 31339370061863) (lf 31339370061863)) (node (lf 102157552558725185994768402) (lf 105012756185100) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582645) (lf 81370840170516) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246859) (lf 837759151358033948) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 134153237332004) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 945863679390810148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 117108525670547) (lf 1116998271643877440) (lf 117108525670547) (lf 117108525670547)) (node (lf 1116998273120780456) (lf 138550143057966) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8929278100447367282850) (lf 936849883938816056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 1098986069003108400) (lf 3440913) (lf 3440913))) (node (node (lf 221207) (lf 9150404794865009737744) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 9150539929242110165056) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211047) (lf 115455701016658) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 8117513257211776352326) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 981902372551442456) (lf 12550791339) (lf 12550791339)) (node (lf 51132995624981) (lf 105013292859412) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1062930883168141332) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 819747502097350696) (lf 11745239183) (lf 11745239183)) (node (lf 16443187379) (lf 9150404808059149271080) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605853) (lf 1062954526560845862) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 801731996492890150) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 963883580894396494) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998013082) (lf 8043645207327418089526) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 891820491177246788) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 891813885987225656) (lf 3391773) (lf 3391773))) (node (node (lf 855771900466610318) (lf 131951059927056) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047094341) (lf 136353669906516) (lf 7047094341) (lf 7047094341)) (node (lf 62129722695761) (lf 666609713886167052) (lf 62129722695761) (lf 62129722695761)) (lf 3244363))) (node (node (node (lf 11342585989) (lf 3506559) (lf 11342585989) (lf 11342585989)) (node (lf 26941189349415) (lf 7600842270470639566876) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 990873288258060308) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130805) (lf 9003001981259928535060) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035389090458612408332) (lf 981891932828155950) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 101717107957927) (lf 131952670539816) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763703452) (lf 107764957872176) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 7748542329347709157414) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 909835989198389318) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 7748569360841078079544) (lf 3227943) (lf 3227943))) (node (node (lf 417827) (lf 1080949679992307736) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 9150666037728258162766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541456) (lf 936825693676109836) (lf 140753663541456) (lf 140753663541456)) (lf 3293523))) (node (node (node (lf 13624254603) (lf 1134996725959720976) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 105563585773596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 107764957872164) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 114354578391076) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 1116999922186387510) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 7822257252446690033710) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 860288695843356722) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 891813885987192880) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 85771570872336) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 9298239979323086733370) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 111063493050442) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 1098992666072973372) (lf 3309875) (lf 3309875))) (node (node (lf 100617059377319) (lf 12214255640) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071970524325265550) (lf 105015709261880) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315699) (lf 81370840072212) (lf 16846315699) (lf 16846315699)) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p31263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9e1ab832686570d5c195432d86ae0cb224dc4e1093511ee271847a88f3138c23c447d89c611f21f2c4e507c90f2e1c383ca879f0e1c1e743c9870e0f22211c38908450e8e1c583a29d3f0d7c74f437b86ba0dea83fc1e120fd3ee61c58fb89bfb0d7c6fe50818722420282ec56d20b940f6300903ca0630e3c81850018706400284ec52f03dd405e0289016a06b0e3c81a439f87160e7a7f4c3631fd1426e0218fd49fcf0d7c7f34fcf89aa3f3a7eec0451fb909ee1b1827a85030d8c140439d87160e721cdc38b07350f7e1c783de87b30e3c1ec43d7871e0f5a175c36105d50bbe1b082ee85e30d84178442f872210ba1a0c35f06810cee1af833a86730d7c19c421383c2084a107c1e1041d08560f08214886f0e4421b4431872210c2106c1e104190ede1c683b685d30d8417442ed86c20bb27e1c0c31f850aee0f282ba849b078c12643b5871a0ed21d8c38d07610ece1c683b287b70e3c1ed43dd871e0f7221ac39108690de61ae837886ef0d741bb4fbf871e3efa804c361201142662d785de8e672104399406184f2031c05f8060a12f128c0df47498e9206aa3b0c8410ec11fbe40587ee8f0b21043c250958b5e176250fce09143d424e0e7837ca123153433643a38a720e8a847c1e50cfe19e415d508d818e030c015508b8a22007c1084de19c3a3c440b78de09daf19f426a86b69c13422c704844d1dad422e22284411c0d42260e28343210f05340bd4f8d888a3e327c7c44d088a3e3a842c0bb037d1d163d387449d43054433b841909353a7e33f833a9bf737ec74f8df9087e3a824fec5ab0b52147a41fc841107d27964fe908513ce0be44f25085860a0bfc55a49fd860e0bf418189fca10702940ca4eed9cbe3e542218fb293e31b4c36c86b285f70bec4f84edb82ae027c0c64abf8dea165435a4a1f9c163bb42218eda940f3c7c71084431e650cf61af833c85f70bec18082f7157d0bee56982fb168527c650389f105ea287a840c101086941fe0278212a0fb15342a486e4a0f708fc19d42a783be0a9a759c28d161d10ce1c881010865370e21d8e3902ea370a6fec67f067937ee7598dfb087637f2759c44908863aca83ccb8d15260d0c5b8502b8dea40aa1bdc6f906f541de1c88432a0eb222c1808918a0e700f40334fd9826e019a3b5cfd90ed541c60588270867f0d7c19f506f86be19fc19f506d82b2064a835c1cd014a03ba13fc36304fd41a61ae81cf06ed419e13d90658b6e16cc28f50638dd21a827ebc3870ada3f5c82e50618066416a82fc35f0be617dc19d505d83ba01dc11e505b8a5a0e5a3d7c8090f5d1cae404872a8e5b1e6439650598a1a143c3454fc98a9e3f2282bc40f20ab03041fd505386ba1c140cb50518e0a075c1be504f8b460d6c14680b104dd413605f80eea0971be41be50498dd60dc2823c1d306f9015e052809f00ae014c01550458a561a5c2c550438eee1c9a820c077047540fe120824307b91dde42487768c2b147c30a8598a07b042c21b42db86b20b6a81dc139005605540df503990b21daa39fc8510e7d40de33d86790a3d08460f08210a06b01fc1ed4fc983c23f221bfc35d06fd40ce33e84d50d713f8e0658fe2a06301fc1ee502f86b207cc2d18271034a0b72816c35f0d0e40ae2d486e4a0530d7c34486e4873f01141cf419783ae0dfa0cac195035a065a80ac501202a162a813c30105f62cea0f6c52903d9409604285130a221434126815d0055408e2d785dca04319fc372501f8dea1aca80ec81d0ea9406e3f388590e5d406611381eaa02f142428183b4a02b206c424880c83df076401881eea027159c2c3501183b207ba807c7ab103b20e440e500d8d2e184a805c16902514026323813b05d91ef63de88490f51401e2de8414a00b1ef44248750a00703a403150018a6200dc22683969fff111407a811a9ffb14cc0f74ffb82363fe63ab872990421ca27fbc12f0c663fd60a38ff38cb63fc639b880b10893fbe2d685dc9fdb06c40d7827f0dbe0bba7f4c5af04fd17861ac812d0c6a0b7432d878310b220ea035c67d096501a6035800f00d116361c78fe88b13163427b85888bb7176c36a85e09fd7159c2c54fe98afe02241ed4fe78d0e0cea7f0c51f0b7617cc3724005800a000c7f04fe581fa03ec0df4fe38b720fea13ec36304f91af62dc83fe80af05fc0c2809f037e03ec02b46bb8d761b4435e405783c202a4015817f030a015a7f0c5e9054d3f7e36785cf10ae3f6642c88228f6721243de47098e121eca40bc00500063f7a3b1c8490ec51f762b48fd88e1f1c3c3ee470b8e16205a7efc3230bd20aa23bec70f0ef93f761c5846b07393f6e3df88390fb53f6640d858a9faf0f3438987688f871ef4424881a84f30d8c13c47138e261f0a1d0c38b07411d76424875c9fab0e2c1cf4fd38ef61d9641c87648e4320a43904139826a04e40154fd1826e04cc015437d86ba0df27e7c67d1f9b056c2594fcb81620a2406e4fc980b6084a7e3c78b10b221321b9c35506e53f1602e805f00553f0e36b86d5048209f27e0c1af036a064a7dfc15702b60f7248ec1e1003e144410a41eb83b207aa469c6d70da2056419e487d90fa2474439828d11a521f67df88e1051221f27decfbd12313efe145829510d53ef646b828b126d3eee029805780ae06fa4c9c28b052a264a7dcc0430745) (ReplayFast.packedGroup 6 0xac419e51a385fe04b431a82dca3430d5c33985a1101d467e09d848aa33b18cc32b519b82aa06328ccc109020a06fa8cbc1250319465601e8128a32704b40978b4aa323004400c8066a31f05640c6518d86c20c4c0cb518b86be05640df5189899e13ca8c3c159067d271e4e3840508122f7a4e3c9cf0806271a8c2c6d10bbd460e0ff8280a30316e406583fca2b304c48ac517f865a45f63c6879ca19b19dc866517b89b60744836480b8b7241c4065827f1016080410183b707fd45e6098863703561e1c16d4209818e082413f5177829a0d5c0e1917702ee033c8bad1750e7545de3a091758e6604fa8aec5b922b945ce20a84f2a2e319c4351516f851a17328b6c14722d71cdc3c3514ba29605ea8b4c03d00c5459e09982e8964302cc0588b20a2cb10dc23a5163a11a09fa8b0c391071e12c28afc59b21e94576065827ea2b705640c851598c6e0b6a8a4d149028d43de87b87c8a2af04c431b902aa2ab057c0df51538e0a13ca8a8c6d10daa12d48a7c1b707f54506189837f0da61b548a0514d8e8a05f28a5c7430f2121560a6867310aa05f28a4c7330e75451e3a286a0a28b090413e514386ae1e2c388832b02560a7c176513d83fe09ec13c86df227945060ff913f84fe44f60dd82eea27708fc838c0cb20e1408e1279022a1ff074487f5139807a44de817802aa26b00fc1ce51338e661e7c1ba513180b2121c2a583b6a14f070408a8149214e05e2897c15b099e064a896c165067944ae08a8178a2530dcc0be91278e861e8a861c6f72185449637a85952045411e3819046a247139c35c415782aa055c7e2503b814240ea880c14d220144860aa8157005544061a39100a23f04b40a3504b83a6412a3ddc7250f7541262ad9048a0df0564837411f82aa047c0c8511d8da61b6435c511b8dee19fc35c51198c7e1b9288bc5fb0dc944560e791138e060df2888c70b0ea5443e36a827e8e970ea4389c7130e9544360288062a21719f426686b8a21308fc86981b720dd441e0a6834302f944161a486eb06e50f0e3da83c281b702c414480daa207434c36d833ea20319cc19650ff8e0213ca87ec6eb06e61a8c87dc8210f3943e60ff82ef03763fa287bc7eb08f943d605581a10ba143ce021839ca1a31bc486850f18e661c7a877d0390e3943b61b890eba14a051a874cfd105dd439e05c83e4a1cb1a2425b50e383e20b72870c1150285437e2c9851ea1bb028c04e802aa1b7010405450d986e642c406d50d789ca02e438850d5817e434e11f827ca1a342d485485cc90ab1a8c3a2c74510a9433e0a88677065943360a8849ca197093412a50c9809e0842863c539073543160978146a187074426d84f2a183056c25a50bf8a9e0eda85ec671093942ee80e858aa173059434484b4a16f04540bd45d1865a08d413e45cb8ba21b042e550b5838a42ce3788372a1631c8c3d150af817e09f283dc0bf20f542b641385cea15716841d383e4a1531e9441650a78e7e1cc2852c7370f45428e1d383c2a143406406e509f8f8e1c7283dc5af04f941c62dc827ca0cf169c138505b811a160412a504981ba40642e750418e1e1eb281fc1cf06fd40be025804d037d40ae0d58812a0331c944164ffd8b5a0ff27f6c0b301b93f5e2d685de9f9739e42988e869d43110470a4dc3818609e24f2c5af04f5218611a832c80af010402b46158a6e185242fc4491b8521761b1906690b70a1c81748598a6640322f0c2ff0bc1215e2708ea090a319ec815484f80ee3f5a425c35b20e121261b1907a85f7279417d484186aa412241cc38320b520a62b6904090170e3c81f480983663fb20cbc701032d1fe601a8ffc8f4f14cc80841ed83b207b2210c52920310a8e0ef82a283cf07640f3437586aa0dd2137c35b04dd08e60ee8238847b077411e423b83ba08ea1e8c38707a10f360e58fca85bb0d6416e41fd83b607f20fcc1db03f107ee0ed81fa84e30d6c138426b86b609aa1d4c38707990b661ac82d885af0d6416b432986ae0ca2136c35b04d907a60ec81e8846f077411b42a983be0aa2152c1df05490dc61aa837086df0d541b7439787060e5a1c4c38908410e161c283a8883b0e2420e44258712109220fc389083d1276270849c8e8f1e9c3a347a58f4e1e923c9c7a70f251dc63d387708e731e9c39c47258f4e1c920d5c80b03551d0e40587428f9b202c3e647b990161fe2391c80b0e451e6640587b88e6f202c39b47758f321dd23adc7990eb51c6e3cc871a8f031e643c0400d90120032402c80910091f5640487d48e33202438c47df90121f7a413c829104d1f2e41487ca8f6f20a43db47e590821f923f5c8410fd51ed642087b49043214442747f590a21fd23f1c8510fc51e36428878c901f2164407471190b21c423f9c8590fe51f9e42c87e68f8f21643e3478b90b21e2a3c1c8590f05054e41081529067208441948039042200a3cbc8210f2d200641c88008f7f20e43df477390721dca38ac8390e291f4642587d08f13212c3c4474f90921d3a383c8490e0d1f5e42487d68d9f2184367481590b61b3a409c85f0d9d204642e86ce901f215c367450190221402406c80f0a011d3e40685008e9b2054280474b902614020d5c74d03551d1e3a781aa8e771d2c0d547118e8e06aa0a9c73b02a50036388800c8e1b1c3400647078e0e0032197c357065d)) (q (ReplayFast.packedGroup 6 0x328e893817a982b330416191fb19512fee03991f896d30f9c2c6416b831604a205bc0b7087205ac660844d226a32b253ac49f2061246e23f878780a20eda237c0770ada0f3a0b5c46f0cd20d841ae831f18da085c8e78755103a19a405b843923e232f46568ca50a5211242218cbb197217d43c3862d0a6e05ac65f478798da14a434686b116d111be05b8439021e47c465684431972481c16240b7a4121e1c3ab883318da00d43ac872b023611bc48d8cc1016e32fc6598755103a02d465583490b15246e05a92010c260d2465540b78a6e11bc6368035016e32ec3c387590f5e11941cd91fe9187178c154446f98da02dc65d85210a6a14cc656846f19811e1e63680352022148429a91e7195902de63681d90f0e33043fc8c6d241200d43ac872b016e046a3c3cc6d006a11a465685350f0e1d64808478798da14d401a86cf8f5e0e5a05ac0b519550c96028900282d732cc8fb40b598da32f42948325006a40443ac8719021e0d7c0d981b906c60d7405a8ca702d630540c6816f14ea0c8c65186cf0aea093403680968d9f096c0b5c0b5194e31b465e8529064a00d48088755103a0d7c1b1816b0646328c127807d049a32fc652856123ed05ae19280b5194e05ac6608c6d197a14a401a90110eae1e5c3a8877724120d7c1ae82a9069617bc0b98cb91976116c5b18115141502d60b58cc1197a31b41af835d057e481c6548cb904521b3c05a891a8d9f31b465e816b19820afc6549207197214a4192803520221d643959209021e06cc0dc836106ba30540c6816f14da045c08d82ff08862a1c8f78cac816b05ac6608c6d197a14a4192803520221d643959209016a046c221843f195a1b3c65d40b582d633046368cbd0a520c9401a90110eb205cc1a38cbb016a110c65686cf8a763ee20b5cc6d197a14a4192803520221d5c41987590e561d443eb9209021e2fec1af835306c20d8c1ae860524020b3416582f3053e481c65c8fff088a0e240b7816b02da184c42c8c15068e32fc5988afb049e45e4651826119490c966368cbd0a52310c46182f3057a32ac65391c5042e07a43ab879723c61b3c191832519451b3e1af836106ba2cc4505834b234604b40e0864f8f0e1cdc0a143259886230c1618cc1197a478c327864d18da14a48e2821703d21d5440e82bd194e32ac5fd86dd0dae0d4c1b1835d046a483c65f86b523fa32cc34b8b11064a16142e086cea41f310c655835f06c615d4127824d182a00f40368021241e05a40ba812908ce32ea907cc6d006232f429491c5042e07a48fcc7590e32025a8f1cc6d197a14a48e2821703d21d5c41987590e32310c461831b0586330490082bd194e32ac1af836306ba2d9c3078323068e1a5c6518cbf0aea093c90751c59886230c1618cc124020af46538cab18da32f4294835f06c60d748e291e303d247e456087590eae0c8c38c88331946183c2ba824f068e483e1268c1500da00c404b51e3997a478c636520d8eae20cc30751c586c20d74325831e91870d841ae8ca91186192c11982fa96d332fc2e08cb30b0924961b0836306ba2bd417f89f29187230c6368cbd195208a41af835d123708cc56048c3924a0b046538ca918da32f4114852903d232ac3a9870b0dc61b5c1ae83231946078c48d861f0c2e188411988c3194a2da4568855f0bb2163c29f851e96d316f42e091c5197d246e6368cbd195208a41ae891a924b31b465e8ca904521b5c370835d198219b4328891b84662b4a237c46f073502de0b98caa816b1cac9048c6d006a07645fd835f06a60d841b1835d0232046c0e080b717422d8c5858b3d1236187c0a6812d173e02d48d140b78e5631b401a9209023604640e081d917f60d7c1a9836106c60d743118629175624945b48b451622468c0a6812d016b1e1c0d580b7016a0032905c5f50c593ee62378fb8a40317a49008ca6a41303d40798cb9194e481e1af8361240b042c30082baa40715cc2cc520186be0d842f185e70576042c65c51ff872e32b2659c5691966328a8feccbf19561b741af86d706ba330435a869716d13f4e38a809280070004001823d1fa60aa23b8cba705fe2d02367c5a304da1dc436751f9997e32ac36e86d706ba47e466051fb99560d9c65251f98d6a1a5c56a51f78b82161a659c35f06c615842b3824d011232ca38ac7150ea947d621c839aa3e71d4c3858755103a14a42e091f29ff304647fc81eca3e7161c27d855ea3e314ec1cd51ef8dae1b84234866ca3db11fc21951eb8bde03e41c444698a7611a41cd51e990661d5a8f3c03f1fa947962f48610a3c7089c65251e18bea42028efc36106c64776027820ca2df168c8b751db86ae19cc40751d98f061e6a86cc6f103960a5486c51d78f4a1b3a8eac50f076a10aa8e9c1e303c209ea215c42b0915474637d85d8a22f17fc88b46a38ce61a8a8a2c02b211a45128e7c03503cd473629d909aa3971c040ea841309e5472613e827f0486080c28f51c78c66194a8e2c5750b31470e36986df0bb14706319812f08f946fe0b28689096546f605d80bd005546ee8588374a3730534339832aa2a7075c8a951ab8c6e04c416e431d83a60c748d551b7825e18cc23d51b58f1a20528d9c75b0e9946c614f8605059546be0e98376a35b0c648d5c6ff06fd46a622b812890ab0d1c42a51a79fa200ac15682eca34b) (ReplayFast.packedGroup 6 0x2d40f883bf1b1203a411980648e9f1d6439580b50a860d7c1b080f50886046c0b483bf0e9e0aec00980210152487415f8dbaa43b03a46cb4dbb8036004c05a81f11b0f08cc033474f8bc617dc1c180b503b61d443eb874f084615a42b684951b7602dc6c34d3f816a08740f48c210ea21d5c3aa87530ec61d7441987730e1634fc6ab921d1aae02d42a1821d03e21b8c36b835d0abe48e46ad82bf1a4e345c2ec8cdf04660d9c5684d3f807648ec6638d3f19be02d42a1821d04be07ec14d80471a8f03340314d3fa476331c05a8543043a076c2de8cdf0b8a097c6a381fb105203a40248d431a7e0f9c20a523d84be337a91dc35f06c615d49075239a40e352c32885e71a2e0af46938c4f088a216291bc497079d48d62878214a46707a4918d01d0b0d000e19180029853305c8ff8c28a45f17042af5217809e45a24f9c28d052a27ca692c5f520ed33fe69282c119fd484e1af8363194d482628a824ca3f303d48f7c35f06c2481c15d85f71b49400e07980f518ee481c6474d6d807235a60f586cf0eb132f60c584670251329e12d82510aea093248ec45520ed02d68fc80b506a30d44294852718fd0d466a98535192d02d68fc80b5123a48246538d53197a485c01c81eb0eae1e5c3ac87191a460d841b1804f19ea0854281850d0a1e35b480185990d1a34dc6b483670d620d341a88da902e605d46308c350582093c687832319a5400e2ca872b0072400a8efc0cd22d1400e69b8d690c5a10e4236845508ca31846ce8da901ea05cc08d4d6d99ea348c1af86e30dae1b841b1835d0cda187c2cc85df1ac230d469b825106ce09345c78b5f00da0d1c04b4d618076400a653c0b523f2482448e86d706c21b841b18d610c9635b433685370c3e485c8ef8ca70a1a47ba8efd217007207ac3a9870b06c20d8c909855f009e16f410a91118a1a16626b6ccbd016935866b68d609aeb1f2c3f64d6d816a18141b08363009e32f410a850f1ad30b3491382c6994f329c69f854103d216643a985bd0e16157a6b0c0b523f2482448e8ca706c20d8c1ae8d611a7e356c2a083bd0a6e351c8ef804f197a085c66f82151a2e14342878d690c5a07a42cc843908da11543ac87530b7a313c6a5872b0e16157c01a80f5222204626b4c68d0d62349c6a7836703d21d5c3cb835102e605d4627922318413586653836106c600e41dd83bf1aea358429b91df009e32f410b8ce3042a34640f5850f0eb21d5c3d78797245a18b43468d6d0d62314c6958d6924460d9c612817506a148b621c8396a4571d6c0f452298a6e18b428a8598a44f0d7c1b0922581fe0aea911c0e922d14886097919d243f3fc40a1521b851a45bc3b5884aa413329c63f9209192d485614a828d1615484623b8492a2230bfc1828b3a9f7315cc81a4d718a6e1ac43164d6d8d1a1ac46958d6902e60d9c1a84d658bea04042309076997b08c48ef491d997a24746a98c7f1aae329c69f854123be08c410b8cdf1a2e170432881e91abf44442af491d997a329c6b285e9123a35b46418ca71ae2484490a8d5f0ad247fc6654d6d877624726b2ccbd1aca325c6d98d0f0072481c6b68fb91b39359665383bb190634146b88039240e35b46b28fb9842e11040f587590f5e20e26b6c35f06c20d8c106820f00363ee265ecca7197a486c6b6521d8b82337a90dc35f06c20d8c90d8d5b1a0217dc15d802100360854286824d04a5486e65383bb190635c49088d5f1b1f47fc1294d6d86be0d846a98d6d192e36dc6d98d0f070600e490385f705760b046ce801301e20084630844320221d6439587af023641840b483b9186a02a40748d8e997b32f46a9891d923a325a907c07d0499247601c8db323be085c0f587590e321ebc41c843906c20d8c02782150a1e329c6b6891d03c21b740dc83b91b1e139c6d48449087631846ce803d2102040409484b50056018c0b4807f019a026461a520180e2024a65ec36106c6483c90992011ab6355c8ef8231009e085c66f8d17042a1704281850d0a1e07a43a887550ea61ddc40e870b0abe192c90d843908aa11b46a58c4f0bde03e401a8cbd05fe0a9a90dcd570c5a1a3490d85850ad2331a900cca724020eec6b8521b86be0d8c126807d04b5480665392111abe47fc90085690776332a900d2150bc617bc9004d5f994e0eec6af5201a402485e10b91dea40300e49098ca706c20d8c02782150a0607ac3aa8753103a1c2c9009216a4330eec67152178abe16141dd864b0d1a35d46b284550c59485601c83832426077c3a6875b23be085c0f6521386c20d8c29f91eea423159c01c8ca720221d5440e858724030eec900520f994e31fc904c3bb190548062e08ce2a3ff0d7c1b191fd8afe022412651fb8eb607b28fcc0b523ce0d8c1b0850323df013c10a51e38e56046a8e2c295051a2c1a8bcca2d1ff33fe45a75127934e262414589bea00f14341ed4ff985ee0bfc5c64fb98a1e0aea660c4e5017206aa65fc96705f225aa65ec0f31ff132ee1f080cd200d32e63ef8758996b00343ac4cad88c613ca653c36106c6310e2a7805b042902de2b99030816b02d465680b71fba310a636c063182b006405440b5994e32ec05b8c43016a31b42238c1498db31b4659c0390a6a32ae1cb87b119531d6c8084ca789ce32d46538cad077e32f2653c0b71886329602284710739))) (q (q (ReplayFast.packedGroup 6 0xd745988b39069229aa4fdc35f06c21a3463d8c6d18e20c8c4fd4c6d8a5a33fc2b0858a96af326c21c86dd0dae06e408085f5086a2d5c64984b523fe31c435c835f06c231ec34d832316712d5e0c58c7b166f0d7c1b0835d161729bc59d834316651b3e67f8c7088e731dc91d8c71016a0b441af836106ba31ec184cc7306460d9c598400598ee02d41688c110dba06e400284f90a5a14c464d8c9f06121b3c5858c3f18da3484647847301f2324c25982a7016e1dfc64387df092e108a585c0f3006e046482182a68d9f48ec63880b505a20d7c1b0835d060a1b3c5984309a47631c418486cf864631ea184c35f06c22cdc3118b34800b31dc05a82d106be0d841ae8b0b000a0c2459e8b35060a2d54367861f18f60d145ab46cf85e60b1a184cc77161630fc002846d193e0c2422b8c8e861317a405a82d106c20d7407c82a70efe1ddc3ef882f0846184c3088305024a119c53684bf1925001661f80b505a2001407c8c8f08ae3482002cc3f016a0b440028d87016a0b442f486ce800b02d41688d2108da327c00287790f1231cc10f830906ce31ea6c3cc9f08da34861b08a0098db0d842308a009617043c3bac2f305891b3e15386cf0efd0a66903829918da31fc6088c8f0eea327c16082bf187e31e463d8d87088634846388d9918e602d41af836306ba097c1b38afb1616296c1a386291621366661f8c7918f6348463881b30372064463c80b506c60d74639825f06ce11945854c3d806e0d7c1ae83970f621eac396881d0236162c0b983491879348601b835f06ba48ec67f8c9b18e615841b383970f621eac396881d0236162c0b98c3d868e324c2328b628eeb0a646368c11240e323c63f8775244e30fc61e8c71247631ec64d874f1a4220d261ec299240e323c2f38c6d182231fc2208775244e30fc1af83610576004c0788021003630f430986110dce00dc05a86dd03720d8c1ae8d991b4a326c05b84950966108c25c87e10e5a046c08c81c110aa31ec639834904be2bea6d2c299240e323c6368c1118fe1dd49138c3f06be0d8415d80f1003630f43a78c7a9b33323c22085e7187a184c6cc80370dc61ca4387811b0712108c0b484bf08ee02a464984e720ae322c1d98d9d8772320a6ccc7ad200130f622085e7070602d40ed882f10661d8c3eb8389084611dc24a8c3d2062321c6cc8828987b02d40ed85610a1a14041db854519051dd69038c8f0882179c28a8cff18e2367464d8775187a184c41787d7084612548188c8700ee15b46d24c3da40e323c220851519fe31c415a851b016a0d7c1b18c7304be31ec34c8c93187a01dc64380b71b620d141a48aff09a629626d8c35f06c60d7457d8b0b068e134c52d4c3d816a097c1c181e503b60d7c1b1835d187a2bec1a38a5b0316027c0538c3f005600dc08d80470e0e1c9a61ec0b504be0d9c1a2834918f208dc15e8769187e1cac01b811a924b0d7c1b1835d160e0d1457e47759b3a326c903800b200630fc15e8c7918f6145467f8c71191e11042f387750c2224946394775906e1dd4417804119fe31c405a86dd037236942b68c8700fe02dc259818b01520334639821f187936963b18cff18e202d46cc823a9b3b145467f8c710ad2481c64784410bce31ec418c6970c2620c440e90449b33097c6394d3f84be337265ec75d03f531b614c8c7f0a4e325a14cc3510531316601d8c6c864b004c01080a885330a641928c61197a34fc192920718b2110c6ce4c59816a00e462c4d8781e247e26b4c4e701dd32f669f8299064a361c65e4d218f5e400265ecc610072481c65e8d21088635a265ec039240e0afc6ce8db7197a07aa6c3c0b50432311c05a82191b0e33ec15f8cda9b0f02d410c8039240e404465e8cec9a7f0c946a94cf18432337a65ec5e7088a03d43a887590eae1f5c395883307123ffc08c86110c2607043738ff68e9f11142f3900c85330c9405a82c1244e145428382bd0e9e308468b8041043607a43a887550ec61dcc67f8cc71a4e02d414c80cd19be30f612f8367052d0a6666f8cff198e349c05a81db0dae097c1b3825310520a646a185bd016e01fc2cc8ed701511d3e15e80b500721d3c41b875b03d6086410d8cda8e9f30d415e92270a2a178c07f82c1240e010461e874f19fe36dc3098cf1198a1a6465e8cd099e334dc2f186130d3233c46918925816a0d9c12f892499e3010465e8cf08533097c14c4cff86be0d8c907474fa40e0b0407f8c3d007202d43a78c59843635a261ec041087230f421c80410882111c0b58d98987b369421d816b1b611d3e15e92270bc60a7c67f8611057a481c14f8cff08823482192d207016a087469f8039064a0b0491385e3057a07b43ab88330e9e30b461e8c5918391d3e1df86d70dc219b405a81f104661d3a66bc051244531662208c538ca218423a7c36106ba01a407482fb1a390c9669f874f181a00ec1df83bb18b20c94629474f9a7e00e405a821d03da1d643d790010e9d333e01d83248e9f02d40f8835f06c21d3c61e85f70576004c00d82bf1b0d1d3e01c80b5043a07b43aa881d0eb21ebc395920706be0d8c3a78ccf00fa48ec126856119ae110c1cb4cd79b4247dc6764ccfa40e0d7c1b08ccf19ae03d422185f702360aec0b483bf0026008405480e919991d3e01c80b5043a07b4903874f23de3694009801b057e) (ReplayFast.packedGroup 6 0x331467f85610a0a1dfc1624153989a113469e84431a6617d40fb8d3b007214d407b8755103a1d443b180b503b615a42c5868d058a19a4316850502a634b469f882884cf330440941f7807214d407b8751247633143ae8763016a076c69b821d0a86337412f882903f634b4024807f0ae634ac1ed83e7077e34c20a9c443089234cc53a8d3481ef02d40f5821919b901d60028299036606e407b8c21183630340c680390a6a03cc80887510eb21d5c3aa875b0eee1cac3cb881d058a0b2c0a982a90bc601d461c86690a6e35c43168c310d1a05cc1a740758eee03cc15485e309fe0a8c3b1838317ee02d40ed835f06c601d460b8c291fd6161c34686690c5a14141268c3500da155c38381f51605054e079838306c20d8c1ae8323182e30a40fb811b088611246168c310bea19a46b88c391fd60d1452d815314d907de1918c29182e03cc1c1836106c60d740b98347068630c47f58c390d622d1458881538542045e05a81db06be0d8c0fb81f50e9a1c1c2b0806d049903de002829902a6313c01a8d01180602d416282cb0b0a1a646ab852f20221d443ac87570eaa1d4c3b187770e5620743858075198e33fc282851519be18b410c864b1aa6150c91740758f2e0bcc07980b506a60c8c2b4834d05520a8c11c823d0d261a3c2f582d504be09a413380751026045c0d581c101ed1a6691d8537198e0c8c66f80f3016a0d7c1b1821904be473c554875106361ddc461862c8b0b313c05a835f036606e41b1868d0b0a355c91d86b1198e353c0c8832302e648f452c4585806a300c29790110ea21d5c3aa87630eee1e5c40e834d198e33fc2b08cdf0b0a17b62e08d52869b03cc05a8353064615a411c823d05520d341a782a30b0a09a413380750bd617b4378816d05aa40aa0a9c0390a6a0b1416590110eb21cac0a98c4b0ed21de42248d0d1a1e0efc34c4779989602d41af83630cd21de468985370f121ac431685f51a16336407a825f02362bfc1a38b268f13312c05a81b303720d8c686819102e6298412f8cd88ef308d42394769807214d480887590f5e1e241cb4153807214d48088755103a1d443bb876319661de40a98c45247633fc6328561188e47dc63041538646054c11c823709fe0d2e00582a882a71da405a40f786461e5c1a581c90dd60dd43d1879b0356203c07b80750ce2054a3bcc0390a6a40443aa881d0eae1e5c3ac872b0ea21ddc3b182f3016a0d7c079844308921e2419182a320ba0aa416a84ff0bc608e411e825f04ce01d43bc879510621a4c08b811506960724509d0eb06e927ee3998146822f0d7c1ae81170692282a418c34f022a28523cac68d0b151de63ca86690ef218b23cac5050a6e36b46c18a751b411de6179868d069e04540b68779180e1ac46054789889200e429a90110eaa20743c4923b19fe158428285150efe36b491d8db3077e139c6c9477f8b161a343bf47898892334466983bf09ce33323bfc6690c591da612f8c468d9f00e4655469989ce341a0b5c6ef0cae0dd4006c7a5108d001614c8c7f1822001463d8c7918ee003461f82c3193e14c42f486cf02d631c491d8cff19361584418416b98f20b0c64f86cf0a62010463d86dd06be1b5c191816b01e203e464786992352062c09286b716e91a661af835d0d32324c0c5845d14f20d245b1416b864617a4154877f0ef61ddc3ef8765105e05aa367c041087229aa0b5c6130d2e1a6464d8c9320ba321c05b8495093e108c647400d98f631e463b81b30372043c165816b02d2064433484650d9e1a3459c8795193614b401b80f3070602d40ed83230ad21e2431685030a0a325c2a189fb0bde323c53a8c8700ee4174427876907c200340238049076a320a4fdc2a90f021d323c4c03701e61e223cac03701e648ec29b8c710c5a0c8c3c4c5e30bea0aa4647877f0886478a367c46501e61b3c64d923b0a6e1ac4638862d0646178c1a782a90eee1e52367c0f30f1215842b486ce8f1314b42328c3d08861e24647416b98f205ac21c84430892323c64986690f13124c273847f1b3a322a3bcc0b506be0d4c1ae82d503561e8c5058a1306171bbc1ba416b81e631ec05a835f06c60c2c638832302d617bc6478c7304be2bfc52c845b02e6324a239c58104a505ae63d80f3061631c41918037070602d40ed835f06c20d8c154877f0ef61e04395876502d6046c82e8c8f02e6321c649849f08b602dc8188b3515fe326c2b081f70a5a1d32185d23b19fe326c2b0852d187905ae63d87b10fc2108c0b5830b1072326a185c4950d6202dc6498497190d05ae05a835f06c60d7441c8c9b247631c4639832304be2c1452c834915f50016608816b00090c26080812882d711cc21c8c77016a0b44179835f06c20d7463d82c5058e0c2c64781010bea10d40b5830918e105ae02086dd037247fc0b584b4861702d416885ef01f20a9c3bc878918e6087c1b3830a88e711cc63b80b505a20bcc1af836106ba1dd44fd8305166231b45a2860b193e2d5c6478c7b08760d1c649818b14d931b664d8c770d1a31ec163832316ae31c46478c6d0bde03e440d8777054d27ee3258775008211cc21c8c77016a0b444fd8c9f14d711042238c8f192604040b549fb993610e45ab8c8f0bde03e421d82a719261dec0c5881d13f631ec5358323167331c467f85050a2a18b2535c35f06c2)) (q (ReplayFast.packedGroup 6 0x3e2a65dccbb1d39493e0979244a49b0aac6fe524b855637f4924c1b505e1491e0968d06a48b0e9c319847ca487208441e4ea58dda3a92920c4cd096948fe27386b6a47b043c14f82caa47306941f251f78aae47da91bc317204148ce01c8396a45f3f9409e522d8c6a0bfc32d5227820e06fa7f8cff1028d15162a28384a447051c7f88656a43b45ac8d1521b82760bba908c60b1965481e229839ca3f30c5c82951f78dda17828f9c03903d532f665e8750a3df006c03147998f3220aa8f6c60b0cb947a625a89ae94d7151453551e3838a0d2442051e1a33210d28b8c0310002453638a81eaa00b053c8a691708bd740141e741498db61b542f54145829206640a251d9833e05ea8dad1010ce646d28eac14d0ce644128e7c44d196547261da80c704f146e60ae8fc4a3531bbc09690ec9ce308ac10f8e70a33f1bbc876518993de2b4417b8abca1db0724876518588c60e728a2c03f00c544be026848aa253016c1084ff38c6a3fcc69e50618dde0724830510780b2121c1db51058c6a04b481550bf809e013417850ad8b721052855c46321e536c60088db087870f0c3e45061a34647641b850458daa1b7c310866c98370dc460d879ea087040c0df503d874e11f2810c1d306fd40360968c9ea007466421b4ffb83fe0bba04cc3e90b19025631a865a8003026400080949fd70af40c64fb182b20cf27d1c33d02063f127cec6ed0c6a3a962e3865b1b7720fc4124db7817e09e26d9c2750b75077e03981de9b6300640314dad839a06326d2c3e92069368602883b4991f046c005809698c303cc630405783c2015a386c409191d077e0ef870c9b3b14bc91942d58bde0b526ccd1d32289364e83291c89b0f1b6c8c24c538a4a314a11cc2990471360e11391f29a7f168c90d4d3d838e447a69dc03103d534d601a81ea94eb0d7c53a4795805e1e52699c033072d1d7e2968fea8a47148c3af40db8396036a696c40321553306381837e826f04dc660442b8c7e10aa695c3472371348622b91ec924707448c44911838a4412482c1d1225d0e0e1c19060832f0d740cb47f983b21fe242dc2fd0c6a216a230c46123c122f60d681b701dd227e482889f12220d0c45e489f868a0d2444f4905920a248c1a388a29a270ef41df8e9a9a1f005400b89fc8d9f14d422486ce9a1b127c1ee4d0b80a241ca683c63505b533fe36f86db0c0627f2678c059076533760da81af031d336600d813523a933462bb83de999b151c1da4cc580aa06fa660c20505dd02f60e680bd037d32ee1dd83bf1d4932ae65583bb07723ec2655cfa3077e3e720fdc54303f508e611c8c20995303040df4c9f8392050a64dc1e1071a153c81b4c97838a072c0e48962992720043ed4c8f8166322e3d1872301b9321e2d8851e990713cc0d681b1096a31de36d83fa98e317dc31646b38daa1b6c3594c6d83aa104c07745d1829606dc2e84c65838a441a630c5e9054d20c601a8ffb03d51ca624b8729106118462ae8610989b11143084c4b985211f2414d1e903d507760ee825f10511dfe21d877e988f023412a442180621082622c5ef05a20a9a386c38701ee03e43864c3f807a08c461ec04f00cd30e602283a283df14a40f74c35845207b207bc49701ed30c63298c2d907e2042386c70f0e1930a63f5873a984b14e484d4c1f8a723076231839a983720fc32d4c07852a301a60bd0fb0d3d303617682ef055e302e103851e966b2cd423a4c078de216840e5840716af0dd45a2d0ad0f412ce612f81fa966b0e4481e4b318ae60f5a593c0510765284e09786ef060a284a582c68902ca0cfa505c349068e282a57fc1e104652aa602d90be94eb1bd4810491da3322472535c04903f5230e65487e0906301cc91b472989fe108a38bc7290e2d1e5e3eb87268f2b05bc7ff47898cfa12ba3bfc49717751dee321851e8ef315cc1ed457f8afe0f723b4c0430a72096a2c3c56707521d9465d85868ecb01cc049475f8ace16fc2c3474d8d2a130a1d4c0730ace0ea234cc6110c96179c07a921107111a4e0ec87e10eb61fe2347c6d90da617ae31386b48b0b191c8cf44fd8a0a140c1f383b500320f6a27cc24502c20ce216ac0f905520b54808423d806a0c8c079823d0ece1d8c3be8751055213e4808434d83f60a6c3b9875e847308e460d42a5a0820e5a151c21903d508e660f82c3007214d480887510ec61ddc3ac87af245a08e461487b30eba02d460e82d104360a8c15384fd0bc617bc0fe8c2d009247b461242a3816a002c00480f903fa30b427d85f5210212541e74239816a0c8c11c82d10586307211cc2a5054613fc005823c80eb001411c834d00e913de377835386e2003432b434f9076196a1a6c535007210e4655423980ea001414c8c211a0202d4627834d01e600d4693834f202213dc27c852f1aae48ec6638323239e0aa40f9877b0eca08e21a7cd271a02313c079803508721d64395811b02e6353c23282ca869b02d467880f3006a0d346ad8d2703ce03cc21c87510eb21ddc39582a7023617bc0b98d4b08b6353a1a6c5330bd207ac15382d58eee1d42150c021049909a6388879a83ef071489440f781f203da0a9c5350072404207bc5ef084501d6002829900ea349c60f80390a6a03dc3ac87af03ee34ec41c81f71a7600e429a8c4d01ee1d5440e8443089a34cc69e85f502a6) (ReplayFast.packedGroup 6 0x48dc50e89f906b6017c02e86db04a22e5c812812b1f4628441a1814d04d24bda587c16d0daa48dc9714aa180ba017c53348e385e64bf20b6d2fb0ade07540b680a5260e055e95792dd25f2055c2cc84db03250d36024834c82db4bec2b7805f00ba299c983816d061e4bf20b6c05d00be4bec53393071f6e08cc179816d11c615bc02e805f14ce4c1c2dd92f9255e1b5491b81d50db609445cb90251f464c62471d2af0db62a845958b5b17be07041ad812d09ca02e48a4814b029a2df419e9315067d05b697d88e300ba3edc11982f30ade017402f8a67260e16ec95786d5246e07542c0859b172e04ac959840102da467c58781470382435a0b6cb43161e05140a3816d21af3e745364b0f8dda2c3a5a1c6ed13a6051c587c735104e155c2e34a6783aa1b5407480e1261e4bb427984d70d62079494c82ca91c71b5491b8a6725f615bc02e86d5246e238c97693070b764abc0e08fb704660bcc0ea805f0db609445cb902502562d0c7d181470de22c3c3974b9780be017436d8251210a409498a833c9687017497d86d5246e238c9769307255e07047db823305e61b6c09581b5028e1cbc1288fa3161e4c348764b0f96862c3c5b38b9706b2053486b530d85160d0c58152ed83aa1b8c36a80e901c24c3c97684f321ba1ac4986531997162a445b78b4d068646a298bc25125da22f498a8dfc9fd705647f5833ca62b079412282b11f894c4e15892e904a14c4629b8598a61f15bc37180e701d203842cc92ed0a1614dc86e930d9fca4c24165530b8c360abc16353098dc6040e0819226a52b1b6c36a9294a10b1b8c97492ff210946e60b091b89f4709147d1530783aa030420780eea60b1bc41b8530382560bba980c2ed04620bc297fc08525d14bee97d825aa5fb16ec2a48232a5f703a4976904381c2039c04e904292bb07940838fc491c7257448f828b11c54be628985190b75410e129904303c63f1297bc6ef06e14bb61c692eca0871b8c36d825320864ba297ac34514ed4bce31486b69b77155c3768dbaa5e3075465442d7825a0b5a977c28b16394bb61c792af24bf03041fc4c1b8dde306a502ca0505f228723b8d25f0ee1469636d8253234a4ba2975c137234d4ba62bc824ca5cf151c1d852dd8a064b7222dc45b08692d965d48a85068e2d92533ca67150d4b8e9718a1693a707140e489df0516274a972ca2b25c70a2c4fa4abf8c362afa1a7c919111624e4377834f115e25047c28948a1ef240c4a490f712a54b862d485ab0a3e33fc15a90dca5bf104c2ed4a6794ce0a2c55052dd8a0a16ea96cc4b709bd2dee0a7814d16f54abe28892aea47f1b6c36a923e9f6f1b8c36d86d525b13e862bb83da9f2b3e547db83bb1f414b6e03d8079037d015602a83b4a47318cc1d3923908f94b6683e8214a5af18cc95252d5855637f4969c1b505d94b460108128a54307542d585ad0dbe31b445e81bb0176368424583910b5a1b8c36f89fd027233649504cff88ca114467f52cf85fe4b0a966c4d923954b2e26b91caa56706bc95952c9860a3e12963c305256d4aee95d872ea43f487c32d52c5897e2e22961c6e725850d3e1a7892ea587070408a92c18c164ad295fc557069d0c361869052a1c313948ed4fb183824382476c2b31f61221e44382ff11d91f2620281c707811ed636f8137201204ec666928d091511e618c905287830e9c09790e70f921ccc3da87eb02820f0422184789d3b00741da4cab99563a7295ec1c506922104006929aa577053c38852b98a1e14542dd4f85825e3e128ecc1c123b20dc295bc11503920d24260884123b31e7c3d187330e86476295ac12d0c6a49c280dd01b236d495e3149256a25b0acc89652b3837603ba3a2c4c10e894ac60ea805f25314abe28b85baa55b045493852ab82b24aa6155833ca54f07840f282eaa3b347640a147e38db61b5435a444fa36e113c3f187e8a54b476c3398347109a1a82951c7f510294a868de81bea29734ac1a3814d22953d9e7b184e71ecd4a7e302844e86270c4c8104c878b6a321a94ec2b306794a6e373860b0cad4a6637192979fca04a294ac4db0d714a4e66c8fc4869f0d3c92752918aae4952947c04102514a360f283910c02147a8a0c313228207fc404528b862e0de2944c2af05d94a1e01d8066869f18cc3f3834e8cbb078c0f08db68cb3197435f8658a50b0d14339860b0d4145ae8b582daa50712dc0da848aa50302e487bc13121ed1d16350874502f549fe3198266a4fb04bc8764c2986b62ed45a78bc715262f3427280b9025a18dc81e81c1029e30a293dc78d0e9149e60f88232865319cc19450f7874e18dc87b5277825a3e161a4919e9dd33d847aa83bb1e9532ae6558f97077a3e12737ce6f1d6208647744e6f844e08847375275809e018a822c31b208949ce187926e89ab13548605271a43e195a937c2ab201149b609d82f088f704c423d526b83fe08ca7cec5571f3936ee2e38dbb0cb949a602883f8a4cf1ccc0a0526587723a8a931c6d5246d498615582caa1ef43dc1f25253a4a61ada821c15d20860cf292fc30505ee2d6a92eccbb1d61496e097924f24b3406c0a3525789ba1ada851c30f05991e6620186ed0aae171c3cc90a2a4ab0be404a47cb825a0e9c31b847d0fda1fc43e587391a5a066c0a3525389ae124a928c1ff1f170c3c1194e9d9956)))) (q (q (q (ReplayFast.packedGroup 6 0x272c39a815710fa26440ab89751302272c0ab89930e6a47147f0897d1715269626090b692fb0c3c5d281c710fa1b7c182828914ca2c049638349164a21043cd878b1a5625f414f810f20120bb44c7812b09c645da4c0c15710fa272c39a898113231b7c187825b04a24a9c5d2856f0b2e093400880211d6526060ab8975139626540ab901513262be41878ba512f6273c4d8898113222694182884122fa053433983570b361b7c6959101053e098480482ed131e04ac27186332055273e0ab89ce92fb1b7c18792a71a56440414f823505d60b2412a82070c5618742b7851e8d4744043c5884d0d4612e425f91e892f725ec4be834713413e1626b86b6939741444e589cd20a247124e5c15720a2264c4e590a30b8a25d480a8af9130a0bfc84b49cb82ae260482889b112ea40544c98af9130a04b417f86db173a0d241a18995134a410c4e58115193e4ad439786050f06491c14f8f84a147055c82889930e6a096c2c0898512ea0bfc8514f8585960cf401e80fd02512e7609682ff233d27ce30d82ca930b27cc4c247359f0a1cd40e881570dc643fc0e88b9ca1ff174c87f8183205e26725cec09f014e2e7400f899ca29300ec0545137a58a2e3a66cc9af029e25f24bdc345069225ea39acf850daa055c39a840103a213cc0c590c30daa424c0e8887d013e029c36d8b9d19b2093c7c08537061e461c28382cb057643de00d899ca12f04b47f88094939f273c4c4473582ae1b547c2909310fa425c39a50d78916124a84bd2950b2e1b6c36a84db0d6e186c861899d082a00746434735a12e3e140ab86d5212607444ba887d013e029c36d8cd9173a0bcc1878581049e27cc8c386d52126264c31a808d0b36428c7f086e7038e34f439787350e42035c0d480b123b62c02851c59b1f39425e7c281570daa424c4ba89930daa424c4ca81d110fa027c05386db19b20bcc1878b9d0b02093c8c38985025a166c7ce89b1134a0d148cf4b9d8dc6094c0f192e902b2469489b49aba42a26ac5ce50438db61b5426b92f29d670c3c7c582070a3e0abc7595015839207044be49b38c6a1b6c36a872f0e6e1e0c42292470cae0a7c30286b713660b2a7f0cb1105122cb24d5c289164926364c689aa9f0b055c62c498d93960a2c4c64f818ade1662759c2c5058e187409449b5868a270a4cac9951369390e2b78ded8b2e147a66ccaff0dbe4bac65fc2331657013c7db49f396560a544f94c4ba61200aa614c233007649d260acb8d17bf0a2458e4abf8db62afc2ca814913f92d06085843496572cac5a04aa19542094a5d3c637074e04c46254ba58db61b7c5bec2ab25a60cf2588cba9051a2c424d9c4d7025115160ab89c0809301242a2499d8076018a4c2c997130a26724cfc99f197e0c1417f8996933f26cc4bb82f7133d2cae1468af49653136487f4b0f835a13ca586c4df09e52be637786ed136127e637186db0daa1b7c12986b503c6186c64385791fc127ce1448af8930b0a2c4c249d18dce2ea24e6cb1b05122e2a4cac995051627424d6c3491835263e4e689ad131d273e14589a6939b27341468289174927365868295165126b64d6828b1399264e4e78993174e0a24595499393263aca4e7cb0f139d25d64ba89f312d60a2c4b24975943a25d414489f89687159c80a4b0f932626ca550c07d015128de00a80230151274e157860284d3003c60a415784d2055c052805f127e274c20989212541274e9668492869f04740c6426984d2055c4e9888900be104c49092a1013a222c1a749d384d222240ab82691116472c249805f082624840ea805d19fe27f45508b4319fd09a613481572396104c2d685ab0b5224844e9849308ce1194851491fa4ba14cc0f4426982ae09a424691cb00be104c49081d500ba16b466685a925be165426f891f254224fe0f18250923f1b8c0709035123e120c84b491f8db61b7c941434f8b5a1b7c94989fc84d309a436a834f05e60c1417f902116750d3e0ab82690daa2c3c91b841309264b2c2ed85ad00ba247c49f85ad0b52472c24984cb07ae119c965805f230a017466680cd042e28dc1a78d13077a0efc2aa8f811c8637b40f4803516b701cc7e9493f922a24fc0e4925b1259247e8e5849308ce119426592cb08262484165891f03ca24649704b4381c24c2486e4b0f82ae124c134805d0b5a33348e584650826017c8c284cb0bb632ac92e8533259624842de80cd042e166c0f487550ee60a740e4891f18da02ac587925b125a28dc87b88b524ee23d2587c05d2396104c49092cb099616b42ed891f18da02ac2cd893f146e43dc4578f85128124fe49f88ad1f0a251a51bcc6d0176104c49091cb19fe4c4c7e2491f83921bbc2c0846708ca12e42d6808d059607949708a3724b622d44a9891f129d28de45789491286247e1a4900484d328dc0ab8413124216b402f805d0dbe498c48f826911c64a844fe8cd921b9247e0ab8a37091a2a4c49c8bbf123e16545c692b717a52a8615a91bd18d928de0ab91cb0926132c2d68c291639274e18787b49243164c2ed491fa086096a441c88705f2220a47fc2f30465238e49082f711fd09a648f82f711f905b607485da82af05b405281cd25f615bc0ab816d014a4c1a0b6c1d502da4bec2b78aa1260e4abc97c85bb11c62c3c52389f9146e139405c89df0daa48dc50e89d30daa) (ReplayFast.packedGroup 6 0x27a45708305159138967128e2f088238a24fcc54904a609d484589f89f4f0b3460a82c69f470b3416f82ca91c7197447142118a920842184c45706113e6e7e585330a6a3c7a7c4c59702913d967c4844d08863d927c4cf51088a3d32792c04108ba0c22790ca07088a113478c4eeb8bce184a6ffcf8f1bfd3ace2ac86a29d432b7c1418b1a9cb33c746598e849c87009c0f28129059529f6371929905960b34984831f05560b8453e4c4b8db61b5435a81490c3627f24d9c3431c8523a656f840315ad220e26b84f28ebf15742ad8bce8c030794625434d8c022d020abc34d02ae4b7a1a6c6d502ae396412982750cba238c2d985b904b640d405289670146097491b8217019a494407486db0daa1ad430f88830c5218141c5838d07221a342cd86df092624e4245812b132223a492e834d0a5e07a43aa8773103a0a6c2e08fa70ebe3e22474c0291116246472381c1233e051c3778343136623a21a6cfaf1b763bac7cd8553069939660ab92fa932339644c88f1d07723c9272ccf171e420eec7954b458de22d1485a4e479522100c5444e43829a07da6f5cee9077e0ef47a34b97971a2e1453f8a1717162cec3768a67822a070417f92b48d471bbc3518374939f155c2e748918dc64782441c88311210ad672c84411c8d055e0ab8a67139e19742dc85b70db61b5436f80a504a2017402f8da109b6090415a86b71f820e4430f90d694cf299c0ab825104ea3e2c5cb4c0b8de20dd25cbc15714ce094411f865d0b6e09042d780bf00be017415a851b00520aec13a8c0b04660bcc2c0859b03aa410c0779299127210045cb82ca910f0be418289fe9107220c182888694cf03a45334c0d8c3e0b325cbc6051b7624da2e6c6f10b99299e0738157017e1b5427984d725621ac412782cd046236da0abc59502ad273e36d86d524ad26be7508e1a93230ef41df8f14865f1e2c19745bb839205020abc157014a16ec12881cd0db601747db82331fd61ed426d8fc082af302c0ab45bb84a224fc4c889cf004a4ba20abca6701d2094449f80ed01ca017c02e815708021b5491b856f0b021b6c2cd840f20864ae495785bb25fa4ac46068b97204a0bcc0958fa312e20b2c30289af171636ec5c649af935e2a4c5e7907921a126be37789af06ea1e7c3d08733104e051c2e68a2a99b3103c2dd4a678ade299c83580a50176094498b824c982b03fc0944c0d8dbe0c3c95389ce94cf017402f81d514ce094495993172109302e36a86df06362c425c0c1c12255172637885c896b71b5436f8b118c3e19b2584d0a921652be6362832c95eb0c3c9538c0c954b0c3c953813b24364a246054a7d82ce06fa4d7c1c9038a27624cbc241013a09524c3c23f230d25e611f82b31d3d25de046825092e34c2415d4967847e094a4b2c5b711c6186c72142b58db61b7c0158e430c360ad416581010c05238e36d86d50d6a052430d90649123238c448496392c60d141a48a7c92c72a941a18b8090fb4b747c04871982a2702433c57707d20f5a3dac6e30af2093497f8081037d1cd67f082951621151636a854510fa219c2c9887121261cd40ab89190f6921c62a2887d10ce164c43882890e6a055c46b87b5927e16ac2d486db0f6a147a438c54510fa219c2c9873502ae24fc438887513f921c636d87b591da1ed2433c73504b5151639a854510fa165412d46a3801a19622a2c5450d461b549458a17051227d23dac2511b624ba2351c6d52516055c2a2896312f225ac1a48c9712ee21f439a86a30b5a25bc27286e712ca0d6c43288670b5616a42cd86df10e20c3c5d2851f25121ed44b4812b12e20534339927e8d47055c4b5887d0b5a25bc27289770dce25941ad886510ce1cd42cd8967133e18d497b879b101e476c338896912e616ac2d486db10e22be22a2c6d5251615143518a7f05122972351c15712fe1516351854510fa1cd443989af127e246439a887d0a8a1a8c4388873135e1b9c0e085ad0b52166c12d82510ba6265c126801100423acc4c3835b01622e0c2728b5f23aa2cea4c3c25b0ba6265c0e085ad15f62c2457a898706ae053427280b3025a49ea4d7c1c1060a0a241a488410f36235c46a878b10e2261a4d0cb17091a2c524c3c25b04a2174c11a899722022bf2439cb8f05122c7a438c59304b51a8e2a2887d0e6a055c5ad8401124237ac3738987135e21cc43885ad0db6096c1288581046a16344cb89a125fe1a8a4d7c1570e6a21f42a28b5b080224846f5898703820c14420879b0f16094411a910113461cd412881e310fa055c2a28b5b080224846f589871322265c5ce886c932f16ac2d486db0daa147c89682b3067a06b42798cff09bd261e37381c10b5a16ac2d486db0b3625ec1a4899110e2261c4d48873132e147c1ad80b909ca44b466c89af0ce244126f5c15713852d6e43e873502ae270c7f885ad04b609442e98f7d1bd63a542c6803108422d6c7bb4ff18692269a65fc30f22852be6896851e93230c3c5d24545982a151243ec73510fa26440e8917b09b6064c97f8250939704bc7f8919c932321f40e881570e6a096c4e582510ade26446d8824c939f1b8c36d86d5061e4c2c721907d1f15272e0e8873504b615bc12886e30db60c3c955824d25fe02048cb81bf24520b1c1728f8a93231b6c7f58cbe930304940ca497d8a0e3e0243ec6d52516)) (q (ReplayFast.packedGroup 6 0x49fc7ce5289820200aa941c30524e149fe93d846b1ab930e62358c38a4f70efc6dc42a78bde0a9a1e7c567079d0a8e29a82a2a4ef0d8431e86e4a1bf163c86f457f811215fa93ac05b24e93eee7dd8214a4eb153c1da5263897e2f322fcc5fd0bf21b9231fc63f0dca17f424552578a723f52923c0c304f949060e081c312d93f1e373867322023f1c350521b8be617c43725219846201a283dc28f0396101406e5067823a048c84650238172419a749d07b0e02104c8118e92a42b273c364865aa41f16542ed51e98c7618e428f51e186ea06943cf8733214947660e582f7226634f28eac6b51bdb16446f651bb8dfe0c6481f51a5839646ec06e519d852a302a8bec40d0b5a44be38085dea25b04bc31986ef06ea1e7c39987eb107e327c8db84450cad44ae37f9020a14b071c0a34ec3a14a302a011c02307b91ffe3e887fe885b10b425b4e93817e31b24c6c9ab1319088e7498ec30452088c732512987624b9c87fc54b0dc9439e554827f0b724b9a86bd1d300564234027827e9da308641128ed0a1a3005400e80648ed7072c1b9470d83961bc4386837284e3168c138876b139f1bb44e74fb3897610647d94f9f8b421bb42ab85cf104a20ac3f590d09f071b7c1774e4d9c9a3e7c2248f82a1a31f3491c50b78aae196a6e6cdcd1f2d3a762898e9c8f3316843cc50b18396035c858837080ab143c02a4a1f943e3c6c79b844d1c3942a62248f18a1470b3416285f705754216032804b00a20ff2749cf051d2639d2824c4bb0c163bb280accdf1fe3486467a4fd99e363cc42218e1c9f6b06c40db80a51b5a0d3c09191bc9f3b01141ce4f758db61b442ec4f5ba41e094a79ac61f0d753c8e3e6876e996b1bec2ef4a55996a079a525ca4b14aa0a2c5274a4d868a2932687c17102ea384a5b0c38d1a1d2b565408b61068e2e62560ca4f15aa0d1c5604aa3868a2a8a108c27504213ba679a8f2307763c6a6d9cee91bd63d3c1dc8f5a95a72ac41458ad28e9f14ac3a745798af236ca792c18b1e49220e37b88829e43071c80a4eff8cfa490237cc6f9251536963209288982b0bfc9234b5b8b4e439a592c52f1a7523b634188ec89ab19f426a4b1b8c8e486a448c54f225110ae2bb8da4826b04d4215415788124122030c6db0daa305427386b900c22d6c8218493182a103c27380e901ca10040ea85810ade16542cb91e7247e186c307815711d2464403086e30dbe09446d9921b1636019c00f902f1d962594448816525d12c6e0ab806103a62d6c17d860511d2166c00b803d12ca420c76982fb172e2c94141829116353b4e7828efd07763bfa60ac06116b6055c4fc86db0daa1b7c60a86b50d72186c31484cd092610d476580670146096a765c051225d305603086d518293b0e765821b1d0930560ea88e31106430c3588ec3058e00f460a4ec987d63332761c6b105993a4e10e8ec09cdf05bc8b84e2985220a2c5564d0f8a8e147a0a4ce291a1e05245c64d0f86060c1c50b48e383aa13ca0a4c3011459018603081570b5e084482386df11c6189c0a449f98026006c03348e38db61b5435a859500c1052630d861f1a1e3fc47ec831e80c31b6c36a80610d6a0afc30f81492096055c36f9191063e42fc03389f9002e028c92588e325d20962727c03f230937ce074825a845b08b43b0879e92b325645284dd397162dbc1a18a9092b32b0c1a18ac8929b25444ac8419129935a62bb83d6940f39bc7644979810a0cc40838166923f25e483248e9802a0074033460f80a233322f2c24104a101862b781570daa1b7c03085e50c52187c35882bf09260754279840f2096094418f8db324d917960ab806105e61a3436d86d50d6e307c6b4821103aa136c273904b140e183c3258311091e22f46e993071bfa2c9c14f82bd11d232ac737925d21162af4528891f0a6607042f24b2595be2adc7ce8ae0940f15bc0ab91910db61b5435b84cd07ba139c0ea8c1f1ad20184307848f1d262c9c4c848e991d2391c5928a0707720efc6f9816f1c9d3a4e2da878724bd183e0ab82110dbe0c7c9258dd28bcb04b43ab814710661cbc30787830bca0b6a6b4c0bf0db61b5435b806103aa35a2592cdff164a23a2703c03d253137fe1dc83bf1ee937e629c91e69be33cd41de8f2295cf151c1f78da08423013c10847ab90021eaa503ca0702de2b9a6e9d2b3210a09426e6cfb5088639825a0d04d04212c967698e93043a3dba048c00b01212b9e6fc8e07043a3922503cdd31b9a08746f849af9e4226bc5034a7d9d863c4a50fca1f1c42111c70a4a1f8896112478f406185e6055c37186d50dbe023401d80e101ce03a482580670032006c817804f00a2052c44184f3218613348c2929909721ac40b382cb14fa093c92582b3053e2d042478061132232ac5738b25143e08641108dfe964b2e14141829116492b9e8458abd14a2070409681470e5e1cc43c1873f22b244ac5734ec99cfe3cac10e8ec89d8739dc10e8ec2a12f492c1264ff19fe20c7a107c549041d424e11f833e94230d0c50845c98b92302a845c9ef13ce0a2c4f14abd956a2a9c1458abc8b9b1734605502b85563a7a6d9c5491b653fc615f82f09fc327a456482f7156d3f2e08a91d88b9342a42e44e438b9a42ca509c1c91425173685485cc86f7005472141d383a60dea7d7c447196538be2988eb69c53) (ReplayFast.packedGroup 6 0x321c1fe81bd0dc90ace0ce84e30c060a7c159914b16d910be1f984e109c62f0c25283f300ca13a421783ef0f0e152c60486e4885f302489443f380ca00b421783f3094e0f740088fd51aa9129e1f9842f09d6129c3e9c08707b91dee365819d034e1b0c7fa474f8dbe0fbc24544a787e610bc1eb84a708fe10043a781bd0dc60ff23a7c4a7090610bc0df80831a19129e1f9842f18d61384253846707ae1d3c2208bba8e9f301431f83b91acd18fe24383f1037d129e63583f3085e129a291c4e509c212345eb44a789c240c41ee8083094e3174226848d1775129e2988441083a1c3c3d68d3317ee06fc24383b9184d0fce217806518d6127c253874f0a460f5424684eb09d2133c6cf8441083a1c3c3d687d300ca30241c7802d0c2200f409c81bf07e20fcc245863f0ef51f4e8008c628f9f030483545238a4631aa3a7c065005a30746aa4611802a009c094458380224b42217cc6b085e0f4c291c4e5091a13342478bad176e182c5da442f8aee15ec016848d0736019463584e1091a13a46048d550dca12045dd84411b3d01963088583106e31ac03283bf09c2138c2178c230a46351440287cf0fa61f5c41987df1a9a179c20e84250e9e10e422280f1251e31423efc47f0fbd20162df84e5081603343e1c0511339148e1e487b31036148a217c6110b0620dc6358065077e32041df87c318a2119c6de842f1a991f0e3e180510b7e13943fc87590faa351c20547c3877e16fc272803d18a21fe43ac87d524ae102a308c6110b071f0c0328c6b0a4a160c40284531b3635dc64a48058f8600b41cd4583805a47d4635852500ca16fc34a874d1006201440f88350b0613fc30947c3906e31ac03283bf0b7e160429284e30802354464986951a9a1f0c23f8d4515ce2f245e286f70bad20de41b8c6b00ca0efc01683bd1a8235ac6498da7073520de1df802d077a30746a04819808601fc05447df89c2138c24f8bc28fb315cc28f476999721072308c02d1839181e30984c38fbe20d21e8cc2f0fb2309c287891a8123139427080770ada0f42032c02d18d6138427183bf077a479c6ac8d4100a2130c640842f1a9a179c032843d088a35446288d0b007a018c0668607025205a40c58c2300622f943a887590fae1c6404884248c0f085c2f3852509c2138c078842524561f82217c0511806246c23f850f164e10bc83b815f00260414978806289870efc1de802d23ce350463584390c223534228845712363544628854f0a8e32bc0168c6b09c210046408035043a07b43ad8807103220dc3b484c30a7e1434292868d0c0e16642de855e8ed3143429286130d1a44bc2cc461188723204032c41d0fae20bc3f0875b0bce14943088c5124f6342a016cc6b0a0600b429c80651b6a32741de8d73123600fc0288da3226a10e4235841d18ce019c3f08035042e47ea032c0651a52367c3b48c93230a36aa694c45322691ffe23f8d6e8f87159c1e487c30b050e661e492930e9901962df83bd0a42140c3ff8d29207644d41cc80651b4f114c6b34065887201443c38453185e00c48c280651b4e200c3a6503b990a246c6484da788fe366a694c5210ed20e746d38d288fff0ef4290804321e634a43ff8da7a30a35da3ffd0f308a610e402191851b36359c028874d0ffe369a6bbc4390bce10743f087d70eb620bc649861108d6317a308c0350c2134a68c28453192a324c6484d21803604a266ac75b21392f962108ce08797139427083ca8fb330bc6078d21184d1f4661b824f19a900b60168c6a8e9b13843a6441d89c2138c2f3841c805b142c28485210a06138427187d1077e0ee46048d6f1b42441c028878708fe367c22085e7083a1c3c3d687d901820e5c800802d0066318c61b8db91aed1f66031802d072d1f4628184e109c635541de8d4100a21e1c23f8d4d0bce1f440348063042e00b401e8c511902111420e8cb903d91f466aa83bd1a821f4461185030f0e11fc6a685e71b42014488380c10fb233845f287e10eb610846404be589c2138c212841d01e203d421c919518a1184630881ec8fb3179c601850b0a1213842718169039a06fc890802d007a3144222841d0f2f1e5c7ff47d18a061e1c6d080511806142c28487d1133a030404d81cd20751f46281878708fe35342f384e509c2138c5f28d51087a10743ec87d118b2033467085c508152f9601d85030f0e11fc6a68da100a2441c601850b0a12141427084011a52316406080e724fe0fec67092db0b5a171401580fd02be3144222848d17c949fe0738ca89a5300ec81883f100fe129c0df80e701511d3e0c58c510e9e34a292bc0d519c1324e27084e30bce10f492b8c93083949ee10b81e8a4af138434a843d098541062228693083d402e03f802a9b7b00f42f384e109c600c484e87510eb21f5c38c841d084a10e400580f12016025a6dcd2db01ce26726aec4e109c611042f38d5d1071369e01d806309ca033420585c319dd35de01580e71fc93576820841c80f301e403f83fa879313942708567079132861148d34879701cc1e54c6b98d649ec6ae4c6ba4fe31ac01f92571b7a3f5428185211b7232841de85bf006a35dc028878708fe369c958870f00c94ac620f92a188720e72032c4e50eae1f4c0f5840b042e0334032529982e2131220fc4e109c603d420f52938f661ff293fd27b1aba))) (q (q (ReplayFast.packedGroup 6 0x1142718a2685670114016843923e210044918493066a1e1c2da8ae7080200b432f84a72052138c5e482b316d9129e33e84cd0dca06cc27943f1869226b21f7c4e1008a1ffa17ec5370bad011617e8401008a3f5c253404585fa03040de81b1087200b430286cb0d8e068c0ce81a70d8610041f7921b1246123c27984cd097235c42eb83f107ee12148148045133627b44bf840915210fc621c802d23e20fc419a442f86ea003432a43ef8dbe0bf40dd83f5091600b42fa83910b6216d421c895706690dfe285851d0c590bf60168955085e0bf420089230c0a1b2c36381a3033a069c36183ef1fc60fec1fc85ad08fe0dfc03284b912e6266c4f68a910812155c4bf83d314e748dc528499b945e28344ec8a2b068e155c83192430ca525ce0ce86c315da28bc50689d9142e27d45158347250a0a2c87d90b287df10e40168955085e0bf48f8840112461b2c4b983fd090a0fbc5398aed145e276450b84c1257a221c1b0899a95db00b430286cb0d8e068c0ce81a70d8627b453f8abb860a488a539c35d22a6129437249ed8c0a045493882f3060a27b41bc8b8e93db26b41a3905316bd26b6260914713492556016843905fa47c420084cd12aa1a122a9c115250510be016843905fa47c420089230aa610bc266895589e606b4035847f135910be17e84011246154c016843923e2123c4aa84b909e6238c0d9842f243618b429b85d7179e10244e0495585fa10044918553005a10e48f8895507de26b621783fc87df12141f7902892ab0bf420089230aa600b421c91f1091e25cc1fe848512aa266e37284a51b560efc6a84973805a10e48f8842e92ab0d7483c8c008aa7123c20083f90d0a11fc1bf8065097201165168a9317a601145b842fd88021c4c21c802d09c2154c17e83fb07f216c42d6838d08fe123c4ab89551799255e29d83a1002a147a4aac4e112aa155c5e54955805a181436584e1033a069c3618d550ca6367c42284430e6e050451447d18aae34e217ec439005a47c417e847f06690bf6016843923e20bf2389c5b507560ff217ec2fd085f0fbc19ac42f077e0ef46a042fd887210041fe82fd06c20cd43898d54866b10041fe848506c21b942bd83ad077e353419a87d30c7d0bf620083fd075a123c3e883bf1a9a0bf419ac4eb03aa3544031843f007a314217ec40107fa12141df8c030dca15ec2438553087200b427084f30c7e35c435385d71ab21a2c2df918b066a290c5f88a9f16b22fcc17e92c28fa3355420083fd08723024389cd9f088610ec6318dab007a13ac31f8fe5030204a22a9c02d0aa6185c389878189c22f32389c6c3034e067427086cb005a17d42fb86050e261e0490d85ad07de161417e927114510bf617e8307060a0bfc59f8abb16b248dc204899a8f0317d42fb85e309c2138c05a8c0517fa2fe407c842505861f845ff878118891c4e270802d0bee1c4c51442fd85e6402450182f905fa286c4f69237032e25cc2048a428e27138408a855505e60c1417f9009167e40fc5394555805a1814365819d034e1b0c911455388023f8c1fd85ad08721f442f184e117ae25544ab848f17e20efc2aa8553135a2bb43898d4495db141c1cd47138ace1c4c1e449ad805a1f441df89ad161d1f4601685f50bee178c3e849ad805a2f5c2708bf10bea17dc2f183bf0aba2f945768d030a8a26b25ebc02d0bea17dc2f187d10b7e0efc2e28b0f17ca340c4d6c9ad17ad2f9628391f497af13842718d451a9a308c07c84251fb60f2a4d6c4e109c626b46128d451a9a332407c84251fb60242587c4691ab126b61278cf88fa313842718d811a22367c07c84250fb61efc1e4809107961f446da47d9871e14dc3ec492d82be00aa41ac1b5037631dc25b477b85fe3fca011c0230a3d129e25384e509c210245d880c11379129e2708bca86ff12bc25886db229d0ace2608045822a0112032c16521c901160d1819d034e0d1c496817a805b0acc27184a70ef6124441a8045005a2ee2022c4010d0a138c5e4402d8ef61244032802d18d60dfc275804486ff129c2718a27094e1dec37e8401106a248c57389ad06320dfa573c4e3151926b625384e3135a0d245c349ad822a068c0ce81a7134a24b69338740906b129c40d46858dee1a123bdc4a718d6138c3bd881b099a132c5e38bc90c162ee240dc4e10fff138c5e1477b894e13842718bc3056610043bd915119051dee25388048d0b13345878efe894f129c016848d073601946358d550882367c1dc87fe894f1dec25384e909d6123c2468065177e28941e98ad9062e48dc66089b908122ef2340c6810d0a147a3bdc4a7091e1234032877b099a133c5df86cb033a28945c28bc115160c144d644a7891e12345df8065091a10048a98a25094e2e12159c2b310361234247840122a620d241bd2ef179d20d6016806518d601145c28bbf094e289240dc40100ca0acc8a9881b103f138c5c38bb909222f1c2538a2690370acc032802d18d610e4022480589ca138c5d747df860a1b2c0ce81a70d86487a3bdc48d09c22f9c51d8b9b094f0c143bd442f9ade0ee46aa43f381820ff2022cdab088e112c6aa8c63008a0e821e9c3070ef50ace1f984e109c62f0c252849f085e0fcc25c802d18d6100426584e9099a133c1c784e509c62ebc4968bb917922a341e9860b178e47a451381150566) (ReplayFast.packedGroup 6 0x3e46ab85670bda079a0faccdf016a086463f41e78a5e48c4592411781f2355c1b1835f23fa350c2b3808d1a4e31fc03a811719be02d410c80f91aae14bc0f48755103a0d7c1ae8d9d0b160a2c34d8d4f031629fc0edc34716bd045e66f80b518fe086469380f91aae14bc0f48755103a0d8c1af91fd1a86159c492858a81f3349c66f835f06c608dc3c08575049e0934610829718fe00c43c080b50432079c3a887590eb61cac38c82a91a02076c0fa816902ea353c3bb836306be47f46a183870b060b0c22e8d5b1a9614cc2f480f9022e0a9a0facc7f00620d8c1af878123fa350c039834b011d076e1b1835f0f0247f46a18073070e02d40ed81b306c20d746278edb02de03cc0478707051207d453642a986be0d8490282bf057a352c6ad8795189d0a5e1af836319be08dc3c08575049a00841278c2106c2428c66f80b518fe086401881e70eb21c641af83630f0247f46a180730126337c1af83630f0215d4126801923bd08de66f80b518fe0864693835f06c60d7411b8cc723fa15d41278d43049a3084039801900621f441548d1706ce2bec0f391df052d1f4601880b504320d7c0d9836306ba313c76d816f03ce296c52c8345052e29a414a859514c90aa615e8d01184200c466f80b50432079c3a8875d0eee1f4415482c30bd2356a3e8c0b5043200c40f38297069703346d842978eaa1dcc3ac8719052e0d0c04742a9816a0aa400481fb1aa508de66f80b518fe08641af836106c608d4128808d053201d4680832315e60b4468b82c31ab614cc2f481e90ea21d8c3bb834b046d1e0605a825f198d1c5e2d392808cab0bd40f98ec08c7f343c6df81731bb1046638b81188be714cc4148eea8b8b03d422285c38bce108a086c15f0219155665e81ea8aa7056c0e884cf032113c625d8856896b1fd43f4442fa576050a1e9c1cd014a064a022c9fd0bbd00b6272842f008a13842718bd9091e2f7451a83d315ca00b48fc8b94805b138c270804509ca10bc5ec848f005a2f7451a86050d9606740d386c31575129e7da906a885f10bc24684f0885f10bc2538045005a10042a990c31246056c1f786d1096a18b428290351209154e21784a70802454c022802d0c0a1b2c272819d034e1b0c5448a23175a2e0c2a98bb489e3011440244a7808a1394271848f175d10be2728045099e2a242669051008a00b430286c709ca068c0ce86c309962e0c5db8a2307e22eb21a9c4cd00d5058e0b1892c866b00ec80542fd8d021f6425a4045808a1c1438086fd09c60bf421c848d103e2f1c2ab8bc485fb0d4c02284e909e21c1437b87010dfa0bf4368802d0c0a1b1c0d1819d0d8618b429d842f094e0cd423f91bf0b86266c2aa8bd117162a449638a2a8b872f4c5168b8d177e258c4d68a928aab155c4cd8d551b5610ec6cf44a7805a011436886d705fa0d4c37e87010dee13a4278840122a210bc316853b02b618fc19a442f89c62f1c5e28bb9085e2b9c0ad8fcd1aca0642217c4e3179213042ab8daa86a701141a9842f0e0a129c2468954894f011438286f70e0210bc17983530c960bf401684e10c5a13a42f98a3f0caa4024937834d171213841828555148a290c1a287d0885f13842718bc3085e01143808353005a181436584e1033a069c3619223148510be02287050dee0d4c32582fd005a181436584e1033a069c361848d0cae18b442385370f4a10bc9118a1a885f0674361842f06ea17146da442f805a1814365819d0d8616fc2e1842e86a7011437e878085fb011427082fd0dfa2f340168605008a17dc17e86fd0dee1c141a984e1094e0bcc80486558caa0c1417c8a028cab286c17f8b3e894f011437b86fd005a18142fb82fd0e0a0d4c2468a3f0e0213a42708b890bea138432a8bf3094e291232ac6cb0d86181432b88470f4a067497b83750bea138495e83450aaa23b482f8a9f047e0a2c531455589c2283c5bc84a78aae1f7c6cf843f1b550d4e36584e1033a1b0c2718beb17462fa4253895506a5129e27084e306920d1454e88d316ed0bf602286d1005a17d417e91bf1f9a255c36986cb033a1bf438086f70e0a129c54a8a9113b229dc53f8a930aae0c141a28c1a894f141c01684a70bee146c28a865520122a9417989730aaa2efc51692b71719155601686050d9606743618657108e1e942aa8a2b142e282c9824973945e2f4c1e98ae28cab00b4302819d0d862e5c32a8bc1145e2f4c5a88115060a4ad232ac02d0c0a1b1c0d1819d0d860d244b98655177e26b451646558d9619544cd497396922d3c96389fe894f138c5dc8bc7094e2a324abc61d00590bf62748045805a255c23282fd008a138c5dc42fd93da1024247802d12ae119402284e108022eec4b98bbd099a0d7417e49ed92ae00b423289ec947f13842478be7147600b430286cb033a069c3618abb173527b62478045137228945df899b246e2b641e9c55d07a5266e512802d0c0a1b2c0ce81a70d862aec5c249578802255c247848d22a601144b9c02d0c0a1b2c0ce81a70d8628945c28abb177d255e2009153008a00b430286cb033a069c36184e317722e1c513849115762f1a4aac4e109c62e8c1828a3e8fff10e4249465585f24af22f9c02d0a76140c3c38334894f2e1c5e492c7144d0fbe2f985f51f990bf62d6921b05fa18b2159c1650d120cf2022c3ef0566)) (q (ReplayFast.packedGroup 6 0x4bc26e863309c60e341c7838110d224641aa86ef060a467c0a38ae50e5e1ccc3c186f709ae410c35b866f0cfe204420d871101560f8c1ff890b068622ba20dc14f11390e064a088a1184204bc31984e30d1a10e41c083550dde07240a3922315ca3fdc39787330a4a15043f391b708363bac41788330eba155c2ae83bb0ad6140496588628ad7007c1c58017071e19d4408856b0b4a3d24535806704623b52610c94120962012450c2f3060a074c402489d829605444508dfd249a0a7c60a889c8f131be440244d189a21e2226ec94109ba0e2c1c88629184130c61dd8e1490d307040e3886891bb0e341c8863311b9257e11a829f06510a4e15582c482af0a4c0ab4941928224f46a78c05091a22ac0ea895f07160e44600812509b211d46ab915b0c0a350449b894f127224bc64185570c6630c24afc6e90dce257a6adc1d10321355e1aa8918929f138c270894e9aab155c3bd4d4f9a9e21d496688aa9a9f00a400f8025002e1fd462789271aa6353c49c4d53891a24ba6a7c1c724b60bcc18282a49283250449e4d4b860a478a4a0c48d0052007c012801712721fd449792c91231240e1a3908691e30e341c888f10b0a2502436c38d072221b246ec6351205233e1c68391119e161446e42678b4e099a6a3c0c107fd350e37591a49a8319cc338890c9a730e9c5ad4d278de20a2c2e74ca399461daa68bc029003e009400b87f49a23168c4a24d0f838a053c0bd42a5a0a6201207bc0390a6a0a9407b4d038a6a47ca680c63d05d533e60ac833899bf24bc1d38926999b0764297856723664042663c5351ad9330688a8804997b01848574caf86ce201437fc6ff06f125ce15582eb05d21b644b94c838b46168446b8c1b124d31fe83a88c698ef1b6435a4903920616144a94223961e088a635c6290d75313e1c6838f0b5a10341fb4c47881e497a622c4cd0f112016014801f004a005c40248798b0a23ba436c86d0b0a21e2613c31720d1246682889188f130e3c1c887889843049423a4c1d85560b1a600c4cf1801306e2dc838d071e032c1ff4c11836a06bc0c84c098b5a0fda602c01f002e018a601c38b071a0e444998927125e10641d38e4c9803056c8b04bff8db60ffa479c38d072204b409788f28d7b032c35e494b85560a9a479c8f30b0a252a08bc5030a1e045a5fec155023a06422e8c3450ce617421e1c3c300a201a494380bf17f24c1c93a4bdd97ba2b7a5fcd15d199a09fa5fbc6af0d521b925f9c53716fd2fa67488cb31e9d2dde74c82211cd10f0e1e1806895a70f9c3bc428596ee2c1c14289a6955b17e421a4983955a260a55ec18d02b2329a555c2ab05e12a9e2a586470f0d0f0e0288067007a23a48c8928717d222441d2838d154e41445fb9307164e0ed45f985030a1e2c6c17d8bf921162b4c55e8aab15960f0c5684bf988261c040224aab825a18d40e486ef17f10f0e2ab83c2954f41440288067007a46449438be911222fdc55889e315564c1c377830503922c9c5f98b1b154e18d40968bf9a44618141664bf780a246449438be911222c3c5f99307164d2fce18f8a9f0556329a5f8c25f19a50f0e20183c316b52fae209912e95a72b4c5774b3f810e0f7a587cb0f1ce22cfa5cacbeb04322e525f5cdd5044e371a5f4cbe900a24a1c9834be9891e2c9a5f3c5ad0c1d15c62b785710dc92ab6564828915592f96281911097bb16f45bc829513052f6611f825096ff419428f857504f92d962b78575215d2a8e5b28a7b954629ec1a48b7e95470d0c551427ba2ba3e8413d428f85220a3c4df4b79934e2de45644bd7829e2f2a4d8c1c9038e26c213dc58d04f52f3640e8588978f17d421a4bc383aa03ba4e6d15d0b1908ee4e689be83f7097c2b481fb000e08ea5d1c6fb00892e6e5cd8e6b04423a8a5cdc22704323b625cbcb97044e08647714b979d5a08847364b95844237425bcc29317152dde147828313112d6663882c4967f2c3c73382211d212c3e1138ed0960317d43ec4afb8b5e1512579c25b00fa094a50cd05114312bb636986df0bbd2b9e2ca825295cb04bc92c91c0957702fc13f4411818216b420883fa953f191c9364a9d893e0d32536c57b094a0f72534c57f20e20f6227ec4fd07ce3f540078011200e0ed2531c49f086929660ff827e948f18cc85b4a4585ee0a2c2e64a43897e401251fc4471a6528d688b82ba9437141c2cc491f9f12247a507c08d04b5280e14f82c493db1dc452340df807a4a2206cc0d90336037a4cdc6ed0f3e1e8441f882724291d1e1ac812d0e8d25ce0da833c83ef1bac0a784bf03ed255e3208955855e0bc2496c343216a05348bf49258d8a0caa476c68325391c0e38190209117083c2ef48299eca389240fc34d0b09201648c891500551fd6445888900551fa60a287df839244ca3e8c64709251e562b983dc8f03072489646558506195238acf6f1ed60ef47b4470785162d3211cc239182117b691781be88bb00c416a434b86962b24583828717150d2e7148ea08647149c717408f8062404438a808e85db1464285859885530d840999227054f18f41764297855a0ba211bd121031907d61488eb2822f27f42ec40f983ea0a646808cdf022e1e0466380f91aae0d7c37186d706c6354c2ec85c116020c8c69341f5822e03e4623411798fe337c08b8c2103ea0d8c1af91fd1a86) (q (ReplayFast.packedGroup 6 0x201400b801f00ce08cc28882150c7a137437e866d0c0a0e2c1c68413239632d42ed899109721b6c2c08caf06da235c0e7848f127a242433981c9071e0e4434e8853109a1ccc153819f029605440a685bb096e22e408780a51b590a9e0e7863d071e0e443c5832b065a0a7c13082a7228606d425b894e8a130bcc00b801f00ce09ac60281cf2256201417b850924a223ba284c1cf092213c437e912b100a1bc42de8017003e019c11981f1016a146c0128517071614441c6824d042a4abc31e86e509ba19b4337868b0c0a3004284828b13221776074931104a914260e488d111ca236c44c8345029a26b226ec6f316210e061e690ef10950a9636d86b684d70a9417b88ef0bba09ac1798381039e252c0dd838d071e142443b438189e2249a135c1cf05e60aac68082a5039217743b681ff129618f496a838d072216141c78065092224ac13584dd10f509ae17981cf0c7a4b54248892b04d612ec49e426b8bba0aac17981cf0c7a4b544a582a503920e043b68d0103fe12441c683910b0a24ac17b84dd039e0bcc1558d0103fe0e341c8886d10d610641d38f73195e09aa26ec3e107220e3c0328029002e1374052812909be300a26ec3e1037606bc0778c6d0802137446b83c1125d1db61b28c7e8bbb0334602426b839e0aac68081f1129606d419c823504d61db414982c70fca043c94f438187020a9417b88ee87030a9417b830107020bcc0e782ab1a0207fc463438185e623bc1c080ab071a0e3c05880b311b214265d283fe89e30e3c1c68c46870323bc1798381039e18f4055838d071e21ac05c887717fe2df21c0c8ef05e6235c05c81cf0c7a249c1c086db16f910be31e82ee854b0bcc152430789c210ba0e7c029003e009400b87f5180a0e341c887930b0a14240e78939060e242449585dd11de19fc27884e106b218d409682ff1156070408a814f028645d4397878305b60a7c74f833d036a122c36f8381124e02e411f88d6885f045421744f18cfe1bdc27845dd839e0e3c1c8890900ca24ca284c8630a361424183862d12720e2c1c685dd127a182c65545dd90c6146c28483070c5a073c49c838b071a0e3c1c88909127a019430589330976139c7ca45d78c6a0be432b456b8db21ada278d06f09b645ec12786b883eb0c0c0fa437d80c217720e7c9390ad61b9c339851b0a120c1c0e7862d06ae0e341c8837d180224ac499860b09c212ec41e8585125e18cc7d984f10fe61ee427384e9109a20bc409869d126e166c2c085d6907b0c1c495856b06fa24e4600893311de18d425d84e10dce19cc1ab8d1705fe4a6c41d883d101e20846419285198224da1bec37d1155137626e8d1111b11a8623d84b509e10df60b4851b0a120c1c0e7862d127200a41c5801707220df426f856b126624ac09490488ad7073c49e437d839e0df4339893c86fb073c49c838d071e0e442b5837d0c5e1b6436f84b7095e06dc25c887507fe139c45e8855039e24e4183893d1256249c49b86e70c16139464192a48ad70e3c1c886d109d212ba1bec1cf06ae24e4183838d071e0e444349161096e12e436d887503aa0e041be893d1256249c373860b09ca3f1c3508235104242bc46b85a710f220542c2856a90ab02341c083571d2617742c09051100a1bbc0e28c6510aa1d0c46e894911ca13942d3881290eb053418381cf127200a400f8025002e24f449588750dce0d1c30581c3135a1fd243cc1cf12720c1c49e892b125e1b9c30584e325ad21a61c68391036a122c3c9c30709250df61a1837d100919d62ca85d8839f31141ab89391266138433b81cf0cea1e4c60247fb8c664a8c42b4793880200a400f8025002e0e341c88413126e1bb4641882f0aae1fbc3e69239125e161447787f50c6a30b491647898dda355233ac1cf080224cc33b84e106ae24e41c683910cea249c60d8c4f11ae24dc43a85a3051a1bb42ab87891fbd19d6207892683af075c88941cf9266430c0e791530cea2012131c6ef04c519d649c86ef060e00a400f8025002e24ac45587f5097a0d0c131c3051f95073e0128321218624cc49c8517097219d443189371156313c4939125049a235c2d380b904c6073c402426382a219dc27083570052007c0128017071a0e4437781c50686098c497858511de44143fa42638dde054433b84e106ae18cc42b87fb0f721e943c9881306e6098c1964863860e24aa33ac3071256430c4558675123120be376838d0722320c40987898c6618d443c892e8ceb24e4376893302a20d0c33a81c5097200a400f8025002e21d414a882f194519d61a183650b7a12e449c8029003e009400b81d50cea02343c490b50f461d0c844882f822a1fd23c4d04d1f7919d61a181c50052007c012801718ca1cfc3ce92f7060a1fd20e7c025002e412c2ca9113039e02a412b447b883211ea2d2c5a10b4623c460d88ce8ad718d447744dd8b42169c47044d180c22aea183c3071271106e37a859500c21762183c3071aa50f8e57d85d887030e341c78d46860f345c26e894109a20e2c1c8812f0c520e0445c81c107c61cbc26b8475021e0c1c0a143e39282134426e83811172070409784e30f061f9c1f1924f1286306c46f835b0e22052c0a6890d249a37f447c829f05fe341a183c307060a1e2446543e392820e0405584d1071a0e3c927894320860ffa1c0c9410c52) (ReplayFast.packedGroup 6 0x1e2c16d44a18b1a29a46b49246811722f404544378bfa128421b47f583ca07841888d008fe702d40df47e983721b92386c2950e191dae375876a81ef10ec07b47e58b46349a0fbc34903ed1df605a921a8edb1bb452342a380720a8a3b3c0b320f51a7e2d78a588d3b14c451f43238a6a0c8a216c52919410a5e0e5919c826704cc14b415f82be10b234bc02d18b519560168cea8c7f00b46a44611805a36422f7c02d1b1917760168cb68b4b00b4684456d805a347a28ec02d191914660168c2a8a2700b46ca4473805a35e222dc02d1b1510460168d628783005c12e86a121190dfe2d383c086f707044d2436f8dde4a421a7cd1319750ce637391ec85ab0c148cf42678bea247211ec2ff1a7905560aa834e83e70bdc83041cf8dde4952001c0150c7e000a03bc40d218500a618d82c6800700a449f81d500061bdc0f1825301d2238c44186b106f5009e37b910a804724d42ee80038046000c57f82f303c6094c49f837f0d420d6c0f2830f0636009c16a86eb069207cc03b889f110222ec44d81cf06760ce40968635016e22dc337814b09c2099c11e88ac80ef24fc0f1825305aa0d240f983450dd61a8434e80a5110a239c487807710dd0b563508901112625840e4812d0dde18d416a80a510fe01de144807706e90b561bf86a106b607940f1889f039e0cec19c80b712b619bc0a584e104ce251c11eca3708220bb2013c0271202224c8d4896080ef0e443cf402783c6094c2c0893f0dd6009c0f988410f3e1e7411e882100ee1a7a11ec1e503c619bc339833b110a239c1c8890e80ef24fc013807703e7072c0e48865014a220203bc1e50c0a0b2c01381f3113623f4305807683e721043cf873303ca1814165810f03e6403444741f390821e7c39981e50c0a0b2c087860b00ee40344404077824a24a2013c6eb03c6094c2c0893f011a07940e291e30f461e743a18821004e1a7c30282cb021e05dc0a5814d0672241a013c1e503c619bc339833b120d000e011800306fe1a840f088c50506434449f80a5113e29f2011c37f1229000e49d81e503c60ce40ac861106420dfc35081e106de11cc2d281f305aa228c141893f000619547328eb91d7e41742b68077047a1d9c3b18e030efa1d4416185ef1d99000e00b86a10506073c0f9851d0a1614640f085130eda008c0e783210a3a079401381e103c63b947368ebd1d9e1a6c34b852f0ad23b84773800308b63b7a3b6c0b71d8d17be40b87a685ab0dfc1b783491229000e2f7800305a916964758349113511ce460834911290dbe1bf86a108e60dbc0f985a488e707940f1833902b20cec3378611039e1a8447588f7117e226c14181c5097e11ca1b7c37f06de16960f281e3067205640e788c11192225437581c50ed911ce0fb905b21f90dbe1bf8321039e07940f1833902b2078475d814b0d4211cc45188b705061bac17a836f0f3e1e8c3cd87850f7240e48d590231166169442790bc8b4b12ec24688b088e7078c0f2833b0cde0dfc35084730b4a245414181c521f916960e784bf126111ce0f1847286ff16941bf461183ca07840f1833b06721b64924437f8fca079416382c50c2211b41bf47e5862e4342308d1bb03ca0c6416282c70c4618423c9c1bb05011dae1a2876a8eff1b548b944b5896a215a350c8d50cbb197400a401d8c6e1a8200ac01d002a018a3b6c1e304a609442c0808d14851afe33e86b68d3b07940f18cf88c7f029449f45dd83c62b9a2d2c1e32096411c176825285b7249416d41cf82ca073a28dc1e503c63a7a03dc01701820d8409d8647260232a44ae807b01dd144600b891e89e30e9c3e387e707ca1b2481e44a7802e129a1c8c635025a1ccc3c2883f0286305432b810f23610e3e2dc8fa0871b11fc554438b8cbe1994372432b80fe436a18ec5d30baa486a147c5350a4e3a12135c63f1bc1073e0f281e30d120d02014ca37127d00965bc828f17b9007e3788b56802f005c012801f00521fd460284f1124e14441958c01180a073c278848f063a007c00b840319be09ac18d806684d7073c248826b07160e341c783911eaa3d4c7ab8f4709ce1dfc7ac4511839e1244495432b8052073c248801702523014278848f12320c74288829104d60e2c1c68391065622d44578897074e0c6c7138f5708863d1a195c91904d64adc08a81cf04d60e2c1c8851b0c3e20a418d832a8a37301427881cf091e246418e8511052209ac1c6894912a623341d3831b1c4d144628d831d0a22100c49345118052007c01280170fea0c7413589190392302c3d088270f3e1ccc0e78491091e3014378838b071a1fa40a38511021e04bc47985a511ea04542e78311116a37ac27390828a3713c4602451783923b0c64f4509839a465a23dc6fb21290c7619581cf063a0c6c23d431d980a073c195831b063a2014446848f0a111446135911e8a13254409781c904d6073c1c6838f0722051c39787e7092213c44a283a7207a3d5c35f894d21da01946008c4514f511ee00f801700c60e34135838b082636ca1b6c63708f50cae00f801700cd09ae1358d16854f1bec336426b8a120bcc00b801f00ce30140e7912b100a0bdc13592511d2623ea135c1cf180a1bf41798017003e019c135912b0466009428b838b0a220e3412682150c7a137433682a70bba3ef44c842a784d6301417981cf2256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b4001805d01c218040af486ba08e104c5f580171d2616b4380888b014a2fcc24788cf25ce21ac38a88d104322306560834906862b1a10cc219069d21ae38a834f11a20ae410cca07044e08645cd83b91db90ae652b8a4d149d05760ae8852802f104c7498c6d117a02ec5f585db1b0e16ac0018881002e094415c8ca6802f104c2ed859318da02ec7498bf3002e329a0afc593118221ac0af84de802f000c45e88ed002d21d643a8c0290831bac60b8840928f251c165433d9d5e331c7c342b98006091419e82b91009300e042824c98032d7c53f8347171d24de77689371f1a0ad25ffcb3b160e2e1c38b8b8297e7411c18f4bdda3322ab2595d0991656177a5d3c0ed01ca06fa499c9330dc92e9666d821918f117d62fa82ca8143026c050802a974739dc6598f08928b056c4a24b7f838a0dd25bcc6db0d712d5e08e8123005525160dc87e902b22512588c12f028e13c43974af5806207ba573c03d13f204a246dc5a90b56236a572c0b520f90e1e1c38ccc957f000c0c98195007a224a552c16309610f3e21f83ce94f714dc3164239847201d2535c361102e00ac0df810705e1057e015877902bd29a624884de8fa7058c3e94a59863e0aec1624a558596463c15d4a479abe07b2521c6fb15da005c29b866c93671bbc4d94781860a1e0251fd21b0c59190e3218550946f2b8c5648ae113d22b6c373927c85ab04bc16a4a0b902e0c7a08bc6fb022e470c2ec866d0b5222e2502c53b1fa927f600c820c91c3016447081be93c322ec4f049ed9bc6376c1dd8ddc93ab3a1473d83bb1cf126b673b8d6d1e1117fe2ff82c6934b0ac440249659c3e30c470b437d8dea0df24b0ca17171a47045c3495d806e37d24add17911aa221c50b48d591aa3fe24a8c0e712a1193e096864f2345254e376865a92a303847f2880486830d043418930929f191c1ed493586be1b948168934929b0484015494b86360a9a4a4d0910cda18f410a4947a40a11d24a2c5710d150d3e1a7925d24ca3aaa4a1cdb3125e347469183bf01f1250637a85d8927f310c8048aa881d741f47dd40e381d6038c0df493d924e1b9249dc311117219b247ac01911e924e631e831109b9084e12e86a106c61b9413f89270a9a084a49bc2b5089a3bb249ac6830a3d23d600788f492674464321851e827b13bc273848d0279122624984ef091206fa498c6870a3d235646a82ff167524be25a83b4925710fc7c849278c8a190428f457b8af61b92492c8b90591198633086670dc924867458e9107763a3248fcfe5059104f60df84930bda04f48cc84748cc7198c33586e4923b0ecc6d08487204a06fa48cc6d70dc6176238ac7151bfe3df41dd8f70921f04e4678490d9de63bdc1df8ef492171bec45c8909911e19b21bcc37706f206c488749078aa220ba47cc8f90db21372480c0870ef123f600181b7036222340c648fb80061bd443fc87f0bb10b9e0f880b5222e0b9c2b8851e91f3187c37986b491ef13bc81748f5803622520c4c189030606fa479cea91d3610ec75348f1a436445c16548ef807a0b32475c9c11372182c4e148e78c3a0b32472c6ab2435238624383b291bf00fc88648dd8d4a1aac37248db917222b246cc04b24d11dc60b887710eb1235e09c848a901b021c0df47bf836606f40774771805e1cac38c8c8e8ecb143412647278ee228144f645618a6634d21efc4ff0ac2108c24a83de8bd746fc8fe40d581aa00c48a680310ec914062b385ea895712ac3f44337866e09321e7c0f502e200bc1e787270235002e2958567070e125c2f3880d0a021efc387800a823300bc08c876491ab0bdc1828b4e91a3183c4c848cf9bf2176a125c3f3210905861258161220523362728359174d14d629a9232916b179c45a48cb82fe06fa15ac2b5119639742238e44919710ec21e8e4a856b0ad472f486f810a06fa1edc30f10dd0f661ed83d90af612ca0b2cde31bb60eec3078ddc80cb059419f833d0b1a4a3403248c9a0aa0ed2463c52f03d117e62fc90028e53407480941ef9fa607ba1e7c7b30fae1ca2005c3cf0016170a31dc527006e0e5a31cc63b0c721b7c44091d0918b10d42fa86790d6d23064908044917f133447148bb941627541a289d69173188430b851e8e070bcc38182fa916f08cc03448b581ea110c1c448b3960a0aea3eec669046511be23787b30fb9016602c8cc49163059434492a88d1f02dc1ee857b0d710326064802a848f2274123868f0a3d22be33e86b4915b1b7c36a866c9157076452a48a3838e42844e744b58a8e43fa1b6c4b506d9005e00b8ba29143005c5bf489f802e2fca44ec0171bd9045e00b81169137005c8b14899802e259206fc01701bd0bf600b82fc866b005c19a4897802e4752340c0170d01058e00b8162846f005c11b4045802e011244ac01721ad224e00b9120911f005c8f4488d802e419a442c01721d1220600b90de8c03005c300487f802e312a43dc01715e921e600b8aa490ef005c55f4875802e46e2437c01725d521b600b8c8690d7005c67f4869802e3662432c0172379218e00b8d9290bb005c8d34857802e419242ac0172271214e00b90dc909b005c4fe483d802e217202bc01700ad185600b8614905f005c81b4817802e3f4209cc0170271201600b8fc48057005c015451f802e147a2fec557238d0b6e3cf879b0f0a) (ReplayFast.packedGroup 6 0xe5c47983bb1d6e111c75a4319959e2b444f38acb0f962ad2139c2cb04a24644038831902ca27e4034894304e608fc1a5427384a215d418882bb0a1e141c83f8a650b3105960b2807112862282108c251042209cc8ee90d5057509ce12882ab04e6329a0b2c07102ca0cbc01e82c71872019c026805113f246440348251242622b44c88895174e0cc4653432f859a05960388943114229a48638f9b14d2282c038831900d203344fc919111d2192c909825114ca15d421b80ed12aa00f46858ae710aa06040b4815b02b2300c8ae8895167e2374197897b02ca39e48b88dda82cb3e6c0b28ee922e2111c743497b958a2b341a28ae8865f3e6c1978a6b1dd225ec2238f39043a3a1a4aacf9b0cd62554535832f1cf2376c7378e148cd7139c50f443780e219ac03488e92322282c4fc8a6914ca484c7cd8319019a192c2538ae714f210dc4aa8acd15d20d245294a799f360cbc53e8a6b086f26bc50f8991123612d423f843694d732cc6e48e8700660e5c3d887ad0e3620cc00091e502de39cc15e8df494d312440384a65a426018455d82e30cc5282e038831100d227e44a18c3f20fe4774287854921aa0aec45082ca9393197c3328571262125ee76284471d9923767858f131cee37640398af48217078c0859205048a00aa450c61f1435205e4bd89c88ebf29e454d83451505171e58a8bbd170a2d242098a24883700f444a432f94d23c72038d05100e10bc60198dc885c719fc65342df9e7e3d0c1dd8f3c84272d9485780610b3101c61288069019a0b7c983821305f601c44a1834b05c608fc030841b157501c66eb8e7500623c140f7807105e23bba109c2df00d20cbc12885750006250c1a580bf04822f0c27685c7001e00f41668537262221e435282128b8f27e440b8c3d1f062252197c069260e0b7c066825105e305242c68dd71cea3c04018807303de3c12171c2510aea286c2cc834b058e0b34283823f24490b8610488688507296c1a48b2d05062bc216fc2510aea000c171831f00d2250c1a580bf04820b8403085971576082449382df04162284417861b13e6037c30142e184a20b8c4a1834b048208fc03480bf0aea08d4001831f06c20bcc2c08a1b0b3214e40ea93071786100427389f905e20a7c16f82bd05c22aec84181bf0b361d7c0a58a0b149e23744ac86ed0b8e3a9414888230d8a0cbc5af4a0b94162b245c68b8f1b762e6c9088b7694b7292c1418a64946f12345c34a0b85222b844f48a51146e2b8c24692c715b11d7e5488bb3179e28ac5c58bd1038a496c9638559978a12345de428794960a1c52d42e3863e01a400182e304a215d48c8855900c2165c55d8927212d1566034831f05c637e44a185810ebe0af454f8493260e10e40928a0b174639642ac8a4e8ebf0c7c1719191128609442ba80690b32286c28182cb0556329c8ae8da11322139c841826b143e1d7c52848dd943649844c142e3863e0d8402782e304a20844535907311ba3e8a535c2510aea0c7c027894320e64c447d1475f8ebe3962534cec5043a39e22acc559148923b637788ed15d509ce105827294b3082c28f4a0b95be2b8456b879915b50bc6165803d187e282c1784a4f97a62e341a48a92948b2a445e883491715286e988857504a126b628a8a1a930741e46e9855912b10bc644a86df05e109ce139889e92ab29f44d64943802e01a2487c1af031923b6182927c8f93169c3e4408b8176022a2a8c6e70aa1228632e88a0913f197444f44138392104a11bc003046d22ce74e890e8baf1bbc2eb489b8bee22ca288c51b0a2117f637685fc9133474c44d48798cba2262431c4031f3d20f6323887884371974431416d8cba20f20b0c21b02d9030e0618160917f1bdc45f488b893e116428283dd0042141c21a485d83e22b92426c4e322ad1c0e0e18ca2860f070418343f18dd60fc22d5c1c12559154617f92c08827168c5224381803236e21bec28907010ade953885c850b164c00b8015110221342a84223963e29741a38afc82bf2e345c7860b1709041e15782c480cb0a144c1401788260df400b4045a50e27e40b3902e802f005c0af84130bb6005c82880a517d616b43078df90b563a4c864804500ca041c11182b90e29011674981d517d616ac20990c90bb6164c380801700060114070809d01462bb41578a4e802f104c3808017056e019444542b798da02ec20985db0b261c0447681e5008a0adc40240178826176c5f585a90b2616ac5768701002e23a449d80651215005e20981d517d631b40258b410bb64acc2c98aed0e0223a4022870312aa005a381c41303aa2fac5a085db256637e42d68d8715da1c0417787031285087e7f09027043d295e2338ae6949f42fc5354a4d8b1a0952503c2271ec123b69598aed26012216953888491172cac11942498492095219dc60105910bd6128888b194d087e50b82f513fd086e05a821b043e31ca0b6cba50169041e032816d01d2093c6c3800306760cfc083885300a2309447687031b6523b60018aed0df619b482f8a429183000c432488b86660b1215cc8c1057121ae78283bf1df9106e83f850f13f230f401e8a5886fb16541be40658836005e00b815f10d6472c2098017014a2fac2ed8d870b5216ac2d6859300ca29a45f9486b802e21ac0afc70103aa472c20980a3013a02945f585db1b0e)) (q (ReplayFast.packedGroup 6 0x26a204ac09512a6073c4e84a11891a45924efc1b109e5273650889de87ef47f41fb4081a2ba09446538081139a47f2040c08107fd28465088a1c87830f0413c4947928e42e45294a718b1a0942536cbf7120d29ae2b5890694d3139c15a48d7852a2e122f8c62d2416124c2f888d694cb064c8368c02894713a42514a63a2ba2aec20a4a618b1a370a288c5112211297e838857f0d79296e7ec843f215129660c089ea85630ac465347d9935a2f9429b87d91f020ffa525c0a7005501c60388a4a82db1a94355861b030d015e0f880b500ad0156838927502da015413c4891888e38c2301c89d105e180a10cc1b703620632107c1f1016908362d085a315aa08641a48b2280a72244106820f00a60ffa52ac5a3102503260aa8a54818b031406443b99ba60ee42ab907894af0ff40628794854b1b541524a53966a0b2a2b5c6d30ad5061e42e889c8303061c0c081be949724cc3244a21977a26e420485c6942b0d1c1654a0b9b2e11046c445558a861552503c0030b2e20bc35b49078006165c35b86db120d0c8e19185330a523e5a4fcca9313b22a444bf878914dd27be5e08b85068a2daa462ced7118927ae0078d2093cf1b6436f893293c7186435284b5113917d636c86df0dc224ca1a6c34d0bea10d2340cdcd1f1e396c2208e48896f1a0425b49e195e6436a437c08110dd277624783b289131b84244498195160d0c5c2497d96aa0bdc5cf496385fe0c1459e4065802e01922ffc5ff0ebd1c6e044871a92af062c86d4427884e3f324a6ca2316b627d2312c6190c4a147a487c4d718d522ee5458b8506862daa3afc2c7244a0b3202bc11d00ad1ab62d788988d1722ec4f08a21068628520c1c96303050ec693a83b0895712ac0df454b924e0bba1d8cb1b076233c42a582ee850316e406582808c931b9425a86488ccf249c17546618d5a1b92315cfe5251d18760e48c0a886f049c4a64347946a25f415d418383062d9c1a38baa885f34c41df8d368423199c90d8210880f2ebc5da8a2314262e0a1dccf9319663ad218fcb73171e0d0c54a42b985721d7c5d0834716c505960b283b686331874315885685d32dbc5c5834517a10ae63af834906862dd2125c9a7080e2e0a10cc5a30b42297a108c68b0cc1060e4b18a8682cb416425a40718d561a943e540678afe3f8a022c1b5121d0076034804506c60d7400b834b003a4a1c028806901d200ec02286e304960d841ae801719d201c40b08cdb2312100c0334071808a0074943805119c601a40748ce906c20d74073831f03060ee407c404580e2007403480e7250e40bc0bf8ae708d601a40b291af00e2007403480e7250e40bc0bf8ae7092201a400e928702ca039c817807102fe0144074804482cb01a400e928700e2039c0b2902f02fe12445734165a0a201a4038801d250e0af4073902f02fe03a418f90bf0da6295c2794071803a01a407480e700e205940c1c6fd215613ca0b2c01d00d24a1c0748071009a014401d8c3d0422007403480e700e246b40388069003a03a417980e7250e40bc37e84f3030612e4248814b00a2005c01d8c3d011a260410c816515b2429c528421f80a22642108d12b085e087a038d05100d2005c00e928700a2039c074803b187a27e48c880a513c60ae487982e9161e220c855848d09e61b4c36a82110496225417d807106310ba600e82b92136141461290ab13b90ae6034801d014a4a1c02880e90572011621b801d250e01a407480e7009a00ec61e919104222c6c17486d3092613cc2658044886f0bec6d942b9803a4a1c03480e901ce278c026803b187a0c7c4ab80a500a210dc279871504321b4c37b8aab0571278e00e89812136309485591cd0a0a0b344eec069003a039c943902f009a03a401d8c3d13f2464418f84f30da61b5455588951806094a4c0c01d250e014403480e9132110de00e806901ce4a1c817805113f2260424984370b09260600e806901ce464423284cb05960116155804492f70d840819166870f00d41c3495590da0ffa1ebc57707ad24f670a843b1c3524de686851514c512ae2558bdc8af71bcc33645778aee15ea218ca1f093e26ba115c49f0861089611582251d6124ae0e6918e91e72c9c3c385b520a923b65038e8e87ef0fe41fb9181036206ec3da48e986c218f42b848dd89b22602456c59712110a0e3148933092501c60388283115a27bc4768aee850701c414188ad85162ac44f18aaf25922aca450c6f3121122161f390071b411f2e1b0893c8e3709ec047428794e22a0c4ee8a9908262982038c071050e0a4452546ff80c22fda251ca6d0dc90ad649b8dfb056a1b3c225892a843f087c6d94437894610d2198c331065f482415d42f18486296215bc63d056d09ce01c82f08423464461e888482cb28ac50b829113d102f60ac8c02811f15fc15991fc803b007412d407194b62a1200ec071003a1bfc0b288e900d2250c1288575011e0d2c55d88ad0b6e22e2047c9f9232201a461e803d058a0b3430b821080cf27ac55c82f7159500760388943114237e413982510aea00f4033804d2322484c03488e913f2219461f8071062205941e180cd128629942488ae702d2073405e918b0302056c6018abb22ba33442cc85210a0e123c83b808f15b22b0c55b8ae315b6007456e408f97362e545cb8033000201cc38d808f0f62) (ReplayFast.packedGroup 6 0x148408582cb0132017c02e80ed01ca180412289708133094404c84010b0210542dc854509ce09aa085c251000629ac15e810b00ba03b40728e0704723362085c03d0132085c6d8841500c616e402389eb0a8a4ba421c83210612139c11181df05c5025604a830f00e226b4176810b059604f425382b1133a006c026804b057607448c542b1861e0744064413d859613bc2738bfd22b60aea085c07105da0254118813d00be2aec02e810b059607540fc8bc301760ac443241f9811a07e2085c13d0462025418b830f02150d3624184810955042e074840100ba2aec02f85810596094408584e708ea0ad42e3413d812a0c5c1878a6b0462085c09a807105e60d3462c8071135a29ac09a82f30596094414f813d132226144ba8993025a3054790916c869b31642c08a6309ce0d3421c8475091a105c1c78ee913f21cd40b88dc9198e376a1c7c9751326263c790901b21890d361a68a1f144107e6070885300ea040a09ec8f5047e018c00982ba82433db46638e96812b000c15e803d062e0c3c5358231026a01c404a805d027a0fcc25381390242214c4328bc282730c2424981290b0604e424580fd0ef21b4c36c92d911c504f602e8abb000600f410b8581080203a407680e504a20a6c2ba887507fe139c1e9838f087210dc09e848d09f203e47f8841317fe331c4ca8c7a812b0af401e8317061e29ac118813500e216046d8806311ea0134025839507fa02540e8918b194e062c0bf84f30dae40ba04ac03d00c60c5c1878a6b05e631644f5843908ce07e438a8991138e29142ab8094872b00f4031804b11ea36c4087841509de0ffc2b9829b07ba09a40ad8125205e40544c283b3131a25d44c98551038e07244d3438f8252160c9098fe483df45740f74351977e28945c28b9d16910a8615082ba869b264c1d9898d0c161b9c1a6429b8e36094209ac071026a15bc9888135053601c4176860f003a017c1fa86e300a20d44983809d01ce18041654351803a4c1c0f4c09d12a104d6038829b03d214dc028813501d2286a111ce791df23c6422e8dda83d301c414d801d063607a4243847f062e08c455d805f042e01445f282ed076a03040ea840f260e415c09a84a7011a093c05b83350ae61f4c2908b05092a03c48aa87f301f2001401c81eb0ea21f5c1118cfb19da11042e1422381f210bc0c18aa30aae2fc4111434d932625d44c28f21067b18d4191c12d24450b8e7418cc71e350a6e00e831b00a201c45f283b7003a08c41da915d123626b4031803d133a160450d848d05e60c3c18b829b135e288214dc98d132625d44c283b3056a1b9c31a812d0c1613ac91180c91e410a0e78b8cc71cfd08e62f2843683df29841c741e997ca1e1a09acbe524062322038c07100c229ac038801d046201740ea81e903de26a444186b10926000c17186430f7e227409a885283df07a4244807083d301c40ea801d04622aec02e805f042e1a3448e81bd016a03e41a881ef135222fc44180ef0d6202dc249808d049e11fc00281e90ea21d5c3b1883304720efc67a81dd9afe077466942399416365c7758d8883df03e436e836103aa1bdc82580cd0b02100420780e909ce2c9c9098abf0d6e123423f806d0b06171c20982391bf6217c1ca81ef1b5107e610b830f067a104c0fc8cc71ed605d46f741f99d2a05d46e74071803a0c6c03841678a8e1e1a038d05100e2007400a85910b2e0a0c0b381f9082a264443c854483f3165c48341678b2e16440389051050600741188db1002a2714861899118b2151413d88570d0a178c00e89910a8a09741a783231956430c82886e30db61b5411882170d1a0bcc15282510e2a3e142758277047e124c70381e9010204d43a887570eaa059c3ae88330ee606fc4f9834d0c2604ac14f8e090d02150c2ab864d03f2273440b829a938b48fc03842838b36007411880150b020bcc028854716c2278c0318ec9076e246c01e90c3091a0a0c30d89ae850728944dc8bbd170a3c8420485cc810348340f44071803a0c6c37b801d046236c400a85910b2e01c404090c318b2484c17186a505050b8e37b85910b2e29b436c89e724a501c637b8db1002a16442cb8051133a271490989df05c61a9403849df97f2298c4ef42e385c61ada4e2c5910b2e2712038c8e500e129ae18d801c920f186c436448989ce0394074801d04622aec37b85910006094443a84890c5229aa244c00309ce1bdc24984890c86241c30d889c8103005437b801d046236c420a84e70102267462c804b07fe02dc2a982c31dad02062c885972426020433f89330d6e18a42494a53802a0c9419a4a1da60e103c82a88bf016d27169098003138924760ea80510b22165c00189c51352103c07480e5123a09424f1c3c30c1e45742a249d18d56278a4e2c6a90d5e24cc25a878693531bdc47149959ba60d0c1458afc882729bc53f89d91522104c52e494780aa310a40bd16b1a791cd66fa8cb31c290a1e27291a0847b487411e42738812100c40b41cf932625d44c2898f0cb221143f78737249e34f40e7426ba0a2287c1358287091a251a0efccb304e639f46e48e7303be3a0204ac99312ea261431a8f21025a0254422883b0e6e1e0c0a1923d18290ece39a899480ab41c402a40c7a1ce031c06583b29317093c7f58ca680ab015493a85032391073e4c589c50516))) (q (q (ReplayFast.packedGroup 6 0x366038804506362bec8974045803a03640468c25008a01d403880f9000a054c3a8875d0ec648ec10b9169008e01442068fb91fe204840ee80b4824302d42a183bb1672332a06cc04506be0d8c6d88ca681af165403840459bf20f4c20082f3002a01c42ca85d50ba610348288a6b008a0234127921909de279409e899d18b240bc028814b02fe05644788a351102251416586430c5e18145ff835501b204844e08b21039642c406b86c30dd61c743888bef025e1fca090c6ef030613da06cc1210336270459081cb01b2469438f86eb0e662d7469e87f283371bbc0b581838cae066c0cc81cb039220ec4dd84f112dd048609089c105122c0c1a28b2e82430dac1b48657108a1c8c090828901ae0694059922313ed04861b583691376270c4e5834512d101166fc807114d6414420685930b1e174c2ca83d308020bcc90c84e700d236c410b877903f21814161831d0c5a011421c8455091a2c9c142862f0db212bc0e78bd9030604841068c9709ee08da0c1c68b03063c848c992230dce1bbc5c741cf8836073c5ff87150512084220dcbff149e325c38b816b06920f720fccdf900e210346d887790b26163c2e985d50b2a07e2150c47f0c8508464cc896d173a27020fccdb1027a139c2778a6b20a20f4c00a8251042208fc85c906d03f223c415089330e6907e603484e714d60f4c200916913d610e4246821708362ffc0908ba30e2a0a240fc441b97fe293c38b86ef069229bc4bf89d923b20f7652e897f051229fa10cc05122d1084651a8ca708360b2a022c2c30432011446e890503a2462c108862c8667297c4fe83dc8543094416588f106660a823f9ca091482233451c47e983aa220a3dac4d70d751c5e58f8bb717921c5c5a84181839a064c08e812303011e4e41b8b8c8ecb2c2c91688450e6e050c64f81c114fd1cd650884928e372e145de828b16291c5658e8af7173a27d2383c1d509222c3235fcc2500e11a3e3838af68d03005c0aa46658a7201c2326c28b163d192608182ca830323040c046158a5e42ec59245f58cfe15f637b86b4896f000c1598765096d104e332865f0ae2185420985b50d4a0e2a256c3ff0783021c25687e8866f1ac41e04085810a1fa42be83368be32a442f2c28b14b9171e40f90088b871a9435586488b171a9c37244ad895a0f72158c2b1091515be2bf8254818f031c52f45518a56162c80790008a8f47fc12a45218aae266a198c1bf02060cc2147c28f1cf214a478e451b83fe457227cd023109626da269c537147d08ee11d91268957325c4eb423ba38a08ea114c2e504e50896114822511d908a67958e7f04523c0a253c85d0429125650b8a2b052a25b2244c1c701ad120e81a8a7085cf07c405a85d50ba60b9c51a445da46a1d7a173c20705cd109e5ac82cc8827272491441878c321a9435581868783164435788ac84431fd41e041fb844207ea1fdc26914a505b60f0816c8663021419842b786220ada1fcc4d3084d0fc6052892a87a70c3c00e439185fe0e421e7ca430bb50f0631e893a801710f400542e783ca0b9a1dcc40911450ede03f868e848f146c12343b386b2213217ec53705f90e560018896871f07241f842af855e249c17788570f2505d6190817502e637021a7c89303250d1e7fd81bb23050c867118f4102e23792033c06705010c5e37b84cd0d7d0ba60ff8b1a85c33b6c55e42b18da617d213bc2ad055e165c42b82e084e7249c43d426b83061a2c1828c008497270414a8bce8473080c503423797a6498c549422384962e2a106d13714fd07e64e1897f097e26f20f7c3fb07f216d41db41df80e214e40ef41e993862e3c14a8bd083bf12441cd41cf9bb2384c7858f11079e3c3a029cfc90d7a014a0aacdf900e104e67988e1d088a3cda09ac29514fd03b61008868812b0a947c04071803a0c5c076805d00be02541618071014a073411b4071812a000c15f8a6b01da1814118813500e216041798155049e03a40708db726221f647f389910e2a2a8c10681391c8e100c4ca8b8281db03b400a80950a6e1814118813500e20bcc535830f027a36c44c88a1b0076093c4ce85f10782012c2468985132625d41d987d90c6a04b437381cf2446155c4d84155812a01c450d40ed80e204d404a813d01da286a09cc1831b762a8a076c0150076105406287d8813f1ed41ff40998896224204ac099012a0c3c5358231026a01c404f81390006129c09e89ad0dc61b6c36a86df03de261c0768a14827b004c8f740ed894e00f4092888d00c6013452c90c1210203267658492813f01c44d680990006025437186db0daa0c3c118809f059603b40648251230e029487b83468193093c0ef81cd019103b62dc80ed027a105412781cd02a9027e038823100061b8c36d811d027a21f40f48251013e05fc0c2885483d3103c0efcdb103a2262a09ec5b901da1054085c241100903b66db90ac81330254371809918b2000c02e80e703d207e416540998132094404a830f026a01c407682cb021629ac09cc5451321042e37186d5047e09dc1a3801300362f0c03140ed80e202547c0809900060c5c1878a6b0462085c09a803d057a0a6c076805d24be4b7411c813881db00f436d806313d6236421c92dd1092119c4fc8715069e0ba41dc8175198e09cc6f7409984a202542b7830f14d601c45f289ad1f02) (ReplayFast.packedGroup 6 0xab433e8c9b178e0ac20a8c3b7029200340ed831f0c5222ec08a860520f207041d68dd313061bb49108b8720120b04716405783b60c7c02b87e30606054400e422d876e41e40068343052208b450981f116362db2184c3b720f21bb400681c1161601bc32b879f107e48b20a8c003059a0544163825b01fe094c579832f10a6080455d4303859a278412d415180060b3409b82c704b603fc42940618b2e1644484400d80c22a4c1db800d12fe27640308a9314fe072400b8dd30de20bcc188831b14de256409690eb0cad018653f800d12fe005c6e986f113b2076c18f830500c222ec184848d15190186006897f13b229fc18281c9002e374c378806106ea1e7c41f8781151a0544364855712a5018653f800d12fe005c6e989d90de2076c18f806105160a4452e8959157607c40ff855706050c264ec87e9081e4afc544415194ee076c18f8309099a2a3c33b815109ae22ea184c00d12fe29fc00b8dd313b207540ed831f0dee0c140e486f100c213cc2008557003e0a2c1488a5d12b22aec0f881ff06071784537415189c200344bf89d90872076c18f8a7f002e374c37b81c90de20d5425c8151060629bc31a839110210c0e03083610c8e162c184415194ee0544270800d12fe276453f83050c96072400b8dd30de20d5445288a903b625644c182910cae07d42e487a30f3614ac30487b9101e12743188b42801b076c18f83030dee0fac006867b22450f1e33b84e10ff500360ed831f07d60c0c006862709ce1aea006ca7f075a374c1e39079001a076c18f83eb004e2a3c2708a770cee0fbc585890f11760a541818401039627641828781003e2a3441e898287df1bc41aa82f90c6a475c14b43eb94fe0eb46e983c720f2003414a83030802072c2c083eb0b990f1e18180cd078e01141db43c78606076c18f84e71e690c0e0ed831f241e104c53f8dd303b60c7c1e38959060641e400682950396155c1f744138812374a1f7c01f07d70c144ec4303863623e430f831b06050f1e53f83c7060227621e3c21714fe374c14a86f114ee076c18f82970f42209c1e390791306003420485ce878f156c2048297052a301c54486f30c3e1e8441387a30f721f942e58a5d0b023f8c79a88af078e12e48668a8e845b0724378855b045a195a1dbc1db063e23e40ed831f0c3e0c0e00185970b222282006c64b0d921bc42de83b712b2260c181865b001a0a5a1dbc5a314ba1684544915d03fe29bc17c82970f3e20fc1b743078cf6432a0efd15d170501be585812d03be41e431a895b14fe2d7c1ab8913122e076c18f86ed076e009c5c4890f1176299c30686091f620c1c39984bd0cee13840a683570e821fdc4088b81219a16842ce859f00de1d2a1dbc1df20f20db43c489a686db076c18f859502aa00740ed831f0b2a374c0ef907900c228745c1858100be205c0b68799146e3e9a0efc1df16be076c18f8f350972187c3da88bb062e2e2449c848f06d9077e0ed831f0c3e000c2ca85970b22223c0ef857a86db2e1c1b68b0a875f1bcc2ca887e875b076c18f834f8b2a23ea184c30f00be3e9a0edc1db25ea29fa0edc34903b50b4652b8b30832714bc39482a2832300f41844161955240244a3408584620072040c8ef00c5016e7bf8e951ed614c404040578da631da002d0c300b6015c00284ef0dee136c94a8191223a0214129405b80b6015c37b909480b7001426d805b0329048e5128bbd177e26e438b8b84812b269c5838b8d17160ee450b405ba186016c207801500ae001427786f709b602548199295014e064435c83b7036e224c1ff83af0c4e20ba04ac057069d016e861805b082901de314858480b7136c002908280af430c26d800500ae420c2ca841480af015c00290c309de1bdc26d8077081e00540ca8c11032230940db81b90b2e035c2c880a71126025402d89d10c32255202dc0150826016c48383fe80b7016c1f583ad0a96486c2e140958b2e02540914057800a430c27784db0ae63efc0c84005a18613bc26d8057103e15cc7df8005081e0582002c0572186207c2b98fbf09de136c00281619f72064a002c0572186207c2b98fbf09de1bdc26d80050a1e064c50383ef016d0016861805707d20f9c1f08015103e15cc7df8fdd024a13bc37b84db0cbe165c44e81930a7e023405b807f0082093c7e7867d062e040421987cb1266226c0158477016a03e40b08005008e340c3a887090eba0e140fe8d1905a2341226ac7ab072d0d3e26d86ba8247281c1d783fe80af137400184d5218613bc26d8bfd024604943fa80571f820d3c40f85910b2e01441588492903f096c02bc65f00ae205e119801c89bb197c26d80fb81f6137232fc4db05861aec7ee80d681f7197c2b540e381f6038a2c2c61f09250ec61d885848feb1bdc26d845708c223123f9c03117f634ea39ac21700391c5e14a840906d51c5616e81f122b9148614a8521052d195e148830106e9190e2068fee82cb1bf493b8361081e415c47183f3094a2aa44b98164877302c42d1828d077113c69228403083735d469c423d83e208f21b5c1c70dde0c148f091a486d302cc7f684f10e390a161458b090fc908de57b82f713e907e617b81dd9dfa331c73a41cf80be2194402807d1785066e36a8b788307160c16540c98192018a06cc071008a03645768d870e021b94090c5ad11a1)) (q (ReplayFast.packedGroup 6 0x3c635586a510ba37e406ac071102d034e8388235125903462319152812738c4044c3bf1c7901ce03986f10dd62f42039cb8b0dd22e3a007d1690319000600080891cad00060078dc501d200043e18e508003398400083bb1c95003e70080011c96003c731852d09ce397c04980d300e6034472940d3842e01a2068c4e71c0239840008e4b198e0eec15a8e51012f11fc1f38b268127003c7318e010002392c01c8e610a5a033400e82171c4207ac66391710b8209a2007c0011c96003c7108e01062201c473080891cae0eec72883c304660e345348cc6811300041568e4a800f0f9c6d04001801e31a4730803f1c0214a40008dc5184a398c00380e9213643cc00a84150a0a42ac22984ef1cbe397409e8db1133a316481780c5009a013c8c58fbf22ba39041268e530d36383c24b846e800f395c0008dc5184a398c0038e531cc216fc01f800f226a008c1de8e5100a242ac2298aa51cbe397424b8bca800f39840008dc5007e31a484d85030a0a142c81a83bd1ca2014488383350fa649fc09e40019c0200fc7308001042e087461e8e0a8003000472b80071ca63984700852901aa3882003c03f1bf2398c1848e611c020a6473080011cae16fc7008031007e2c941de81e70ea21d643aa8e5109fe15a42b285630eba1f5c38c87d5103a0144707858903c60224348802b01e2001c1cd85030f0e246c23b8e5d084a12ec1c4400789fe13ec21c84531cba0f7c1c4842307c211dc25f849908162aa404b80d101a6382c00383b303f900067008031011a3984294800f1bf2398c39a8b250ea21d643aa87b30e32207415082911ca6394489a8e4f000210541f491e70a0a00fc12a857f0112114c8df813d112a0932000c5411c022c943aa881d0ee61d6438c87510e1200c400780cd02a2024c0008e211c1e001c2e08d83053a16342c48a2b25920f841c242a19c0237e47318735164a1d5440e87590e321d443d980311cc214a42c3407380e62c9428085670fe612fc30a42698eaa13045e6400f8542013c0288e510562012c00780171bf2398c7108f751fd2461472f901f141e371413491151c821a6c181c87313850a861508e51056200fc00b80628543398470085291c420c0c1508dc51c9600c421087510eb21d543d98719103a233c6fc82911cc50c0e71083c317ce0a847258c2523a2083a150c01706060a841568e5685430c441c98e011cc238842108cc70ea61c2c150840d24e90a8621c8be70622398470085290b7a382c2a1855f0c96124c20683b5054229a2188ce6105323802184d1851cbd0c0e4ce8dc48563392c1dd8e60855b0efc7304299844e3882148c4fd0b0e394a13bc3e71f7100862b9849f1a1a219c0108435155a141c35785d5240508b60de86e307fd083e38083e28307005c022818301b106264ce8c59009601340c441838dae060a0dcc9c112da269c50989ba83071b8c2ef41218242177a07cc1b70362063a064c27714d609dc11686e3037a1b5c0d980c91e4a13cc0748045043210546c783fe81931b5c0d986e1008203e421c818309e603a40644183841e3f7421c808d0532062c0c1818b04ee02347ee8299045a083c36e81b906c601c429e82530afa47fc25b84de81f309dc7ee80f9041e1b741af86d703661b841ae80410522032407484f3085e062c15c80d70d690a4636b81b3024a119c62c80e909e509de0468fdd0532083c163422d8dc61b5c2ef85d9002e02d40f88045102d083e00e82c3045904a60208129041e04f2116d279016907d60fa8ba6841f039c070862b03eb083c40b41db933a013c40b41bb8e0242620dac5310c25054601892008267078408182e5101a00aa093c5e7189901be006806f0686015c50b406f941a015e0ed831f069e015c179806f001a070400e831b20f207d41878b0b06860e443cf837503b60c7c6e989950e2e47dc4d181f109a101be02b801d061e0eb40378dd280af076c18f83b700ae16546e9812700de0db404a926b00d1049e0ed831f00ae16546e983b720f207d4006800306860c140a88b6b0c52155c0da895902660b34163810f024e145c3b28277132906d60ed831f00ae16546e983b720f2155c18281b482a30edc83c830503b60c7c02b85951ba605444ac8983036b08b41844151801a04541db9079060a0d0c0ed831f00ae16546e981c10266145c14a8995134613440f881ff0c9e2c2a099c1db063e16442cb8003025604b41398b0a80af0edc83c81f5001a07040ed831f00ae18143138629117604545338b37161605440998343060a48845b6883d0c8e143433d8137037504ce02b800d076e41e430281db063e18a445d81f514ce2c2c0a88b370c36189c00183ad1ba604cc10381ff040a20bc28f8b070b4606d40ddc6470dee009c37285c70b620ed20dacb5f001a22ec83c81f503b60c7c5c38291037504ce1d68dd316be015c00683b720f218140ed831f0c5222ec0fa8a671616054459b861b0c4e2c6c0998d25036a12e415641b5833644740da42ada0f22e1c00688bb022a076c18f844f083206ee0138b88836b2c6c5c382ef036a06ec10d8b070b460a445c4867d0cc201aa148c357097a0f1a0fac6ed075a374a0a8c3b70292256400681db063e18a445d811520f2189c30281c100060d840a883430dde07d49108dd316da1bd443b8647201204ec58d86e510a2) (q (ReplayFast.packedGroup 6 0x3fa0a8c0750e02177c20086e5002e27044dc89a70dde0c140e4837101ee29d43448683138626f425d820f039a29ec7b340f7934e015c4d18005136902de3cf87330289027e37e8065013e08ec05b831b00be01741198a1703fa29fc0e0891500c225245c781e70c4607ac5c2854d0a92081c08a84c1167604b40a087310e7e240c5af90291be61c1a04fc075002e019405b831b046624540a8921702fa027c1c540b780ea019418d80f70516008c0c981d9002e05f40a88233016e0e2a0ecc23b03fa2a420c9c0f705120a2c0c98a2b002e25b20c9c07501ee0a240c98349038a019414580230636076489386fb0c7205f40a885d9046615c430288b907161604103866f13320bdc42041d981ee064c1a481c500ca0a2c18d864b042e005c11391e30f3e1e8c3cd87850f1607645a6812d03f62dbc0fa8d151d1208dc778824f1e8a231c6c18f42846f0d6c11a8261160a2f5c0d541fb86b60534880825f04c20b7436581aa83b30c6c31e81fb03b22dba113c0f70516019400b81930692071418d82f7169a18f42488bbd022a13040fd8b6f1206076439e41fb863609f20ecc78b029a4404695867304c20a7c8a1900909c62f120c9c0f70516008c14480650326449c1d789c28327008c00b81d917a103de0328b07032603dc11d41d98de6018207bc1fd14ba27d40e486a10dfa07640308367046e2c7c2488b15022a13040fd87410e6603dc4fa8115025e16ea0fdcd0f12062c644588afc83b31bf435081fd14ba018458f89f5256e124458a40618636087430f806080cb01941a541938d4207640c9815100ea1a8431c82f3054e1bec8e8921b110208dc1038f8a83b3005c4c48401080a32d42d68b128327005c4c481cb22fa27d458980b3162203de2478b16816f485c04fcc291b620bd2049cbdf1381022603a847f04cd00968fe809e80173cec7bc8f6b1d2a03dc7bb40079c7a009412d80751bee07640128e3f000e38c404991e70a7600040448e330a8200fc8c28e3b226a114c71c800b1c6a14141634089800e38c404488de8127001c71880891c6e0ef446f8e32800f38f400383bf1c6d001e6fb8e131c7a024c0128e3f0b82089c1dd8d031c661d542a78007103a0ab471a40939c0a009471f8e131c7a17041dd8e331bee0a8c0c987511c6a1d8c3ae81fb077e38345b48e368113024c71880251be6022471b409380ea000c049809d01c2007407391cd01331924402409384b600960498e3709ce0092049c093183e00966fc8e131c62009404c840d1c7a0eec71983c3164e085c23f82ed1bed00960128099812638da012ce130132414405b8415004a08ec35e915d0a36080c3c38231091e256c71140b781d207d204cc0b70ae6414404c93070905026671d8e1300061054012823b07d2085c53182031bee026458082ec816f03a405b855307f503f603a80fc813338c46fb80010132331a13ec0030c7a25cc60e8b7d040e188430b893082bb08fc13e827904021b6c5ec815d067d05f631c894a823312fc338814f038a1e8c3a187b91a1e05f485e849b01ea0462188c5e7088a1a6217cc1c71d864292116c35b14a906f68a4825a81e303c44b18a0105f22862078c97d147902d63ef8c9e80eb01d46fc80b4819303c479084aa816b0c7c05a80750dc606f446f822d0192426c1888c590a0a10542a9903107fd08b603a831f11be02d437186d70a8e08b42ec8414863f02d40748075036737e412d40b5816a01d436b81b319590c4603a8c25123102d689a8075816a01d40f8881680eb0c4400b807100ea096a188c6e30dae01d412d81cd00e101d604680c900e90c2623f8d2485e31bc45bf42ed9c6238ec71c843b198d0b963a3884724590b8620d924e858f00fc07488191f7e23dc03142b78bce314a008c88b08b20e840088013126d0ad629788c281fb03a40c440e3a51e03f4071832485631a4c2e24213802e084a157c0c912a10ab629690128543072432b41e18c82274a0c3c1e1030d0a76064838085331bdc45742938e02190a00cc01700310a460c280c9119509a60f282ae849b165c301424985da1f62109c0190425078e0f18874848b281c35d423983c60bc206ac1f5013a035482b879504a508a60fa80e9117d087618d88f883eb005c0fa41fd802e02940fac25b003209420f5c8b9042a0adc04e824883cf2f9498888e90429073e1878292839b177c02285d882a30c6c46d40ff861e0b341628107052631c453d85051eb6096a078c1c1038607144b540d5a0ae103c45f857e8033006407880d5047e05544d6801d24d61d7a06ac6f703aa0064078824f209a0554273801d0472205a00cc01d01aa03fc07882c702a215d41268c0300320b1c40b81f505ca117207fc0d501e2078c16382cd01fe073a06ac0d50aea0636332859882a3078c12289a481ab165c0a880f10aea078c00e8df900be017403880d51f4e0b341638437048a08a422e417582ea0c846f4816f1c5505460028151017e0d8c0e681e3049e090400e88051fca466a0a8c1510aea02f4127850882a3054412781cd01e215d40f183a314ca13a4273859917ca199406a801d05c24c1c45e87bf009e3eec0e7810112920ec424941518aea004401e83f1049903c62ba85370b3214dc2ba81e30d5603c428f815103e21df42bc824f260d054629b81e30aea03c4312839b01a9) (ReplayFast.packedGroup 6 0x411410940c397162cec8fb8b8c80b707f402bc057003a008c61386f925163f0c1bc820104060ddc0d8914904b626b444f808080af008c02b85b3048623d402d40578046007402b80050cba08cc100805b04822d5c1669311016f076c12d40ab91ce109a02dc99d04a1015e01180bb003a008c928809f00b6268c0a689bf134e1bc424a80b700ae03244cc82f706e21e7c16d8733053e02ac0a18495021e04541648623011502ae10889a680b7125402d8b8b00ca02b417b80aa80cb0074928802280b700740119251013e0a545af814d092a015c05680ab00ca23543a1805b03d20dec248808a815b2cec14a8b4c80cb027c0a68357092a015c3c880ab11aa008c17b8b8b00ca016c03981e90ce64404695823505a641c440985a11705016e325801d042e1a3410e8c0d0c3e1bcc2cb839f0ebe17fc20485e30d6e139c02d40ab813e12540e3802301562e2c5a6812d015a1e8c8f18bd10a22015c5b78d1525ee45dc5e7810f181902b639b80ac815f2e745e740ad9a7a1252055c29516760a5424a812d06b2245c04f81c7003a085c01180ab027e043c08981110176015c5af814d018608d41209149015a02bc3c787910f0a03540d540af829a280c19340ad819e02b405788ab1b95035601184e50d961c545c140c3829a071c011907104462e0c27280b30e221c744bb8488817708fc061914904a102ae24a812d06b2027c0e380230e5e1ccc3c1878b01aa02ac11f80c3017502ae09683590046015c5af814d00ca1cec05590f504fe1b1487140658046139436380651705035636d85b917061394059873b029605348498b5e8177008c838914904aa105402a8df91b6502de00e8023025a04bc4cc82e91375027e548813512fd024e0e884d91db6047c525819481172ef446b89b880f3102420189b680d703b444c406590c241c2011d05100ca027c0118793047601ac37780b7060a022c0498633025e01e438d81fd0be207d42d5809d0c0a0262045c02301161c6c03cc079004608ec032862903ea027404cc07500060abc07080e70131022e03c806b016e027c01187930dde08ec21c808b017607f45ce85f103ea01bc53380a30c0a17d47d38c2501ad022e03580230476022c08340bb80d6008c347408b80ea01e4035802300ca027c2a28647011612f437b86e50cfa03aa03cc06b00f2008c3268bd0811705a404f80230f2601ac05b806504c649cc037406b80ea01e4011823b013e1e4c0328545160e2e2c50b8b8f000a1bdc53f81c101162e1c246871b022a02ec035819f034e04b459d86470dca19bc33e867f17122d7c02b84bd02f632fc39e406b80ca027c011879304762c1c5c5854500f22e3c0458b870176001453f8a17091a1c6c08a855703821bb41ad806b171213840a784bd0e920b948ba873f16760bcc0bd926f00dd02ee0ea8a1704ca02e48fb8b831676103c03d406b80ea019404f854500461e4c11d8b8b00f22e3c0458b87142e001453f81c10dee2c1c1ad84cd0cfa22fc24686e5081e1c6c3238481170604544ad806b09ca02e40a591748117285c583812f09e22e0c11480d480f3008c11d809f0f2601e405b808b01264b240834093978a0a2c58b408b813e008c3c98079016e05442f892c7091a1c6a03cc023047601e40fe8a7e80f3008c11d8079142e1004583809f0f26103c5c182e1170e12340118a170382027c3c980650e361304967811516760c3c804926f053e452c5af407980ea008c11d81d5013e1e4c032854500be024c48a8b071716285c0a88a7f00f21c6c9678b3b0926191c09d830f129e2c6c8048137013a02ec4378133011501e650b81c10aae2454373848d170e04bc0ac84f111aa2e0c98383f300f22a9c1ed41599fee285a0a8c02303fa08ea083c1fd0be103ae5e5828b163102de01192e48127008c11d81fd012617940ec40938046027c3c98093051627d496392c91341024e51592c725921562011c01701262c1c50b8023016e019404f85450e02177c200840d17060b8451b409380ca027c107801700ca008c04f85450b2a0c0c049834907ba005c38088dd039a30a2049c0170b26024c03280b7060a027c2a2870122fa073411991e724ea0b7a05bc09f10e1008e0118a170046005c049c9f5051225b2011c0b7002e03ac0a88093160e027c5c688730dce057c5c281c700ca05f407b830f026e05645c387c917060c3c2de8023002e0a4c7c5820722d2041c4404159813e02dc0e3801701d605440498b8d02be21cc373817d01ee019418781370b7a008c09d815882fb005c032809f01d602dc0a88093171a16f401186350c662cec5c3813b061e04dc0accb1b1b4a081c44080ff933a096a049c873038e027c032828901262c5430581590c6a2bdc18780ff026e45a20acc6eb060a272c58b922309ee04b41a28af7061e49bc57e4151816e03ac43981c7002e027c31781510512024c3758b15060a182c4e59223162e04b43238af682a302dc31780eb10e6071c04f8b8d02be1b9c3e880f7971a256c1918b3a81d7019404f854502a102de032809f0a8a02dc31786d30db219d403a8017138226e44d383050392270c47592c709ee25fc07b81d12556056407581cd046505462ca8940816f005c04f80b7069e23aa05bc01700ca269c04f89c11372151418281510f3e02dc41f810f022a175c4bf8999000a))))) (q (q (q (ReplayFast.packedGroup 6 0x72417980af01160c3c0928111025a051c39787370f06211405640af803a4144014805700b607f424a824b0dde0724179830f022204b431a814724461cbc39b86050c161e0c422815503d202b412d86bb15e6255a056cc152362175a04fc5290aa9015e00e8055863600a400e8023023e016a014d051013e00a4056810714de2cec5a8805700aa478a02bc057002e0bcc06b4055805202b40838057003a008c3d1805501922cca02ac743013e00a4056810716a229bc02a80af029a0dec2488b48815b015401480af00ae005c828809f00e6008c05680bb06ae04340e0814d019e2cec5a88b4f23262d2c3398d4b09c618cc3d1879b0356476c3c5915e819f01548288057002e027c0578029015a02ec08681c100e60074011851b03fe2aec2cd812b0f161e343cd8131171a0dc41798809019d04c61ab8131171e2e0c5c3867309ca18cc40a4131860a4bda095c057004600740ff8abb0dbe36dc11a80bb20a2005c04f80af00520154056810d029a0c9c14f830f05d50436039801d00462a4453f8a9514de2a4c54681c90a360c1497b84e30c662a248d0879a817702b402a80af00ae414400e8023017607fc6db823f16be2dc416a8b6c817700a402b801d004603ac59940ad8052015c00e8023015a03ac00e802302862cca056c10d20a201540568029015e015c00b809f00e6007401180bb14fe07241b88a6f0f3607fc54f878b12be36da061c235065102ee086905100aa02b401480af00ae02ec061410d8052027c00e802302862d42061c02920a200740118143167502ee0a6801d0046478c3d1879b0e861e2c1bd9101046a36dc0ff848d169102b600e802305e60ba446a40558052015c00b9051013e01cc00e802313b228ac50b89ff145e0d5428d81ff020e288c6db8a2d09ca168411a823f141a19cc880878b0f1a1e6c40a91e30c660bcc1748a268053414402b802913b2042c04f8a2f142e005c51580af00e6007401180eb141a0154516831b01ae4c143cd878b220208d40ea80c280ab005c51582cf0c6a221c02a879b260901563c58023220208d483890af1446166c870402986b2015c00b9051013e01cc011802914fe2e3c02a80bb171a07c431a915d1b6e2aec5c18235047e166c27291b516bd015602b8017003a0c6c0ea80548053008c0148243003a015c17b801720a2027c03981c9015e0dc43cf87850e6602b4096865d0636033455d81f104060b5c45c829f0592043c64f40cd802e16e42bc823280530bdc02b801720a2027c03981c9015e0dc43cf8785004636dc0f882d7053e007485785b30b6e02b432e88b90051030e18d80a2815f015c828801d004603ac03740ad85ee072402b801720a2027c039802306e21e7c3cd883f0f1602b48ae8db7157608d411f859b015e18d406180cd14ee438454440cd802e44041b78b6e8187005c1b78bd0815f2a4c5e9910116e102b602b8017003a07541188054813f015c828801d00461974075806f013e32f426881f5046a00640f88201011a214c10e80ad13b229fc0f98a92815b0b3c4ad8017015e28ac50b8a2d141a042c9828635029a1e7c3d1879b015a1e143a1878b025604c416c8177219e289c14f810f145210a408640af859e256c00b81c1025a02ec0f980af16e2053405640bb859e005c06140afa60a0332056c79f0f361e143c58af905b9027e8288023003a015c075806f197a13440fa801903fe023410e895b166629bc59d89ff169e05340e292f70f461d0c6328177097204546358b4880af414400e813300ae0c3c0889051013e008c099851100de007402b830f063602b40578295042102be828801d00ae125418d80ae815b4144099801d00ae125418d8b8b02ba269a04fc1350266414403981e9013e015c00e80230636125405689991382269c6a5834903e61e6c0f8915d01760562056d0510266007402b8495063604d4056817b17162914057417ba0a2007402b849506360a540aec789171905664cc89a3138226fc4db8635050d05465c689a70ef62cea09ac13307a6015a099c701004616bc0e68075003a04cc0a8813f004604d432e820f0466163c1008203027a147c8b482e7063a0b220a8c593041d053e246815e82870c3c174413f8376008a09ac0230b5e434c0db81351b0e424a09ac01d0046259c2ea858f0b2616bc32e823f21a627940db82030a3e24d42fd834082670074011831b023f01d432e863908f61bec2d7866d243622041018232822701d43314111815a2662085c1c5142d041e00e8023062a07fc31e880921f2033c02b40ed8c36189c28f40eb817e19740ae40cd969a07cc5e7405580ea008c02b80bf003a01540368fe502060b12036c2410cba201202ac075003a015c01180d700b602fc06682170cba42bc13c8055040203ac1668fe510a609546fc8e07100a10e40368be91242331c57a8de681d7008c02b90af0b6632f402a80d70cba0c6498891f104aa03a46d940a380ea02fc13c8201215e16cc2db865d208a22e41098255132e028c4298601123d035e03a805b0046015c05f801d0cba414c0ea80cf12b6035c85782790b6e16cc10088b9208a12441098255132e028c315833a81af01d4011801d00ae075406780bf0cba090412188051fca040c119802320a6256c00e865d01ab080c49240cf817e197489e81ff12f6042a064c96721aa) (ReplayFast.packedGroup 6 0x32120e6c0fb02a600446198447039a00e4609419382a607640c981e103ce00440108c3b186e03ec64983bb07a1079e074802e83c300bc00880e91865071629881c483b3043c0a9802f01f6064c0af803701d2073607d85310022008461d8c33038b13543a64193805e00440748c22812301fc03e809083131d6c3fc8c8082a7139c01741018562304a018c3c90f7a20e2017c01101f61464017810102a6116c018863f089a3c9434b417d887243ca0a9c441215618fa080c02f0022146407d81010c7e054c22d841d0fc21d6c87984710d2e1fe428e4153805e004428c81010c7e010c22c839c820300bc07d80210a2614ac270851d0072040422d83970f521ecc1e48473093e11445dd410180720732017c0fb0042144c2f7802f006218fc3a688030f5a14d428e403181f6004428c80431fba1a5c1ce84e10a3a0ac40a9402f81f610f4223844b08b618fc0f08696802300bc07d80210a2600442f7851d00621a5c225817c8063064c018845a802300bc07d80210a26064c22d84510a3a004431f81890d2e04040dd8473045611fc20883bb0c2100460c9845b002206ec23941898326116c228852b011a13842718393200211340c487a90f5a127c54e87090eee20cc5f185a508fe31848f2841103b228ea0c9c1930c7e324c72785ee832700cc6ae402f8326071407d802f006614ac1cb87ad10061d343d8875b213a139c64a41c5835634a40e241e188be3e720e2c1ab038a064c01780fb03c235ec20e87e10fb61d6c400874d1afa329462b87f9191107860d581e1226a12340108299032600bc04680fb149a138c206840f13761b340ce81a90d86138c5e48bb9178a1a5426581571b3632543b48b2483c3206c246913483b30bfc0ce81a7009245b48d141cd856a10720e2c19301f600bc27283a90f82200c3a684e7192a06ee27283a919aa1f12024c4e509c601220c9c1bb09ce064a0ddc43901f6111c21e844b037635347ee8c5c837700bc07d913518a23204018c69509c206440b484c900624272017c021037635640178439226900be01081bb1ab203ec7278daf1fba319c0178171037e34a46d141bf8f2e10720ddc0fb0a6200840dd8d73037e368c04b8d850256111c2738dae837f008407d8441083a1c3c27387ad0d3a36ba0ddc021077636d2048ccc9012235120d5c00f19c1064e0078cf2831b138494c41898a3211cc31f8531089a04aa0c0c453185d054e229845a82570f2c3de8d328043003c095802101f500c63ad88068043306463a8533006206046798c1f19c2054c32a87510eb21ecc3d783cb072e339c21c8441004233ba0c0cfaf19c214e4863839f087231240bec7710ff1057e223844d18bd04ae12780fb010e003c6618cf7184a31d467080390f4e1d443d9809119ce09dc1dd8ce4810f003c32a408395a60f9c0418087025503ee0078cfc81d7285c2728b8309c62e1c2708b89005a1b34365819d034e06a4361800f01f62e2c0758b8f000a29fc2468b85022a04e44d3840f117d04e601490f1028103ee2728b8309c62e1c2708b89005a06740d381a9001e005c380840d134e12344918029170a29fc38f811524cd03ae34684e3170e00b4007848f171a273c2ab8825091a20fc0af865281ab0cdc07d40ad815a0b22066c6511abe30d2012c6bd0049028e38085d8813301c412d406d95f6177a032c01d162a04e41b2806501d602fc0fe82b903ea027404c86270c36086a032cb1502721a84928836506a202fc0ea831b0146090c03680cd0206019406a8aba827341445c2412b89de04aa000c13902fa386c21e800081bb0374245417d827210fc2258f3280eb01d4163402180ea00820bdc075252d05de03a818882cb01d40c0415d80ea18aa06cc07501b1056603a84d2829b01d4198414780ea0d320a1c0750945040e03a8102827f01d42bb413580ea1bfa099c07507ad04c603a8932825701d4470412580ea24ba088c07511c9043603a85f880b301d402c410780ea12d207bc0750639038e03a838a81bb01d455640d780ea17b2067c07524fd032603a921a817701d465440af80ea4552056c075222d029e03a9198812701d442a408b80ea40ba032c0751fc9016e03a86e480af01d40df4055998e37d2014c1c701b9008e247863d09221bf40ea81370182103c0b281ef0552238c36d85b10b6a411411588b903c221b200dc07501c5003e0079051003a006c02a8b8c8037003c0149051003a008c00d805b142e005c4d3926b116e08f459d401b80520074011801b0a0a145410d824311fa094c2c786be803741440078057171e1b9c325808b00520074011865d015a07f40c689a700ca2cec31a825b142e029c0e3806b00360474049815f01ed02b6325801d041e005c022813e8117003c82880ad01162e32056c023005216bc535805a811741440078023005216bc0fe89a700ae2e3c36d898716be19cc1ab85b917061394039859b00ca2cec31a8811092a071c1c84057800a00a2007c0230116015c014801d015a07fc4f2869f036206dc2d78209002e083c127800e815b008c01480af0da2261c7e1808b0b5e02b447a80170cba2d5c16682c50bee04f415d40af80ea008c04585af015a23d400b801d0cba177c84a9169116e080c440831d059902b6011808b0b5e005c38081cc8117015c00e90510052016c0fe824b092a)) (q (ReplayFast.packedGroup 6 0xc040e480ea801b2a4c4ec8a9108f229fc0e4800f14a2003401182f3062a1874537879f025a27ea011c0df01860a7c548847914fe276437e88a7001e11dc07d8a6f0c7a340433681f103fe297403b80231512391c8118f231a7103ee09781c905ee43ac30e40c393b22a4423c8a7f01f60bdc537848f151a1244545925114ba030c0e488a71272008c5448e4706fd03ee54889d908f229fc0e4800f0c3a1e7c39980eb891e431454640c393b211e453f800f05e60c5430e8a6f0f3e1e148ac80de801b2a4c5288a9112fe2764204847914fe0724378800f23b229bc18a8939152a003452e85a3079a0df439081f10f42340485982ab00dd003618a8a7f001e07fc680829f055629dc006876b0e1a1e6c544878b01860a0206fc48f1519032684f8d38813f0c345374019803242ba016c02d18b1026e01a85610eb21cac3a887d70be6171425f8ffe80ab015470a40978466013c2534009801208b2048c00923b5021e004871081070024407407580ea257473c4075807200d470a4049a42e08ca023c20122d1011683884a0806f296c49e8fd8806711546924011803a004400b8669185100460088c2500631bec017c00f0241004600b80150b26163c37d804512110026024802f006e004401880090066116c334845508fe124a004c031001200ec0488011082232146b380e90cd21cd401c845500d2486403184931962011c02584ef09da33940a3854504ba027a018c091001200440418411190a03a490c80fd058632c46b58c5519ca01d401840838012004402880330a3a4a1c16182310d2e19542ee80df00eb32e415140378122002401b856d199e346a01bc009007600bc0248091002200dc208851d00a201d434b842d0ea21f5c06f845b08aa11fc1848b27020a0424067806280eb002400e801108da45a4001812901360aba01bc00901d2076a019cccf001100be04880091ade333c308402d806e45a2004c08709ce03ec0758087005e01242708101001200b40b884c50ffa200c3eb87ad00620e0c31d8033010635ba019c0eb010e35cc04b8da2805b00b40648c54801300b403a8c63005e012401984e509c2138c0b884c50ffa201c40187090e5a1eb469984f5070a002408d410181f601240e280c9810e13b4075801107ce01447648b27202e277409280c9091a148c33e862c81f70124080802d0092317c21d8c5d01f6315403a8c6281f703ac04b808681d703ec016802f009213840758d7d18ae05c422484c510061eb431d8d8081d703ec01783cb0f82200c0758049005e04ac293802d1b56063463140eb810e13bc07d802d009200440878c5f0876317463183bb01d63152087c0fb0092040622484431b3636ac04384ef01f6012400883bb1ad603ae23f8b2707da022206fc443083d0246007807519ed00b6048810f010e004427284e301be00b42078a23175e139c85c890505820b0c829900900de03ac0a98b46805b021c08780df001e0244017802d0d9a13940ce81a90d860404511896d081a28ac0ab89e909ce42e448291f901d601bc7218d2f037631f2080c10f001e00b40ce81a7035204e427189bb001e043c00881a70d860b04161900920a6266407582f70169037e007802d09ca13840ce81a703522ec4514840f027226f2048c10f010e00b4270819d034e06a406f840f001e02444de8139145102464828091010e037c20789eb22d1037e080856f120a040400882c320a6024406f84e5004e0acc0889009023a28c45c882b916a6054e17b8d14823b037c00882b30202009c1619053021e181436384e5034606743618153023a2a045cc8ad50e89054e00886050d8e13940d1819d0d86276c51c868b0e890476080802709ca2edc00886050d8e13940d1838f1511044600886050d8e13940d184e317aa2a5c5c98a33071e2f6a080c08714e20fa42b98087002214dc06f840d081e4c4400a86f70d4a044428f885d053503ee273808681bf0b04008409188da004203ac3bb0093004423481aa806310fc20f4021802e01141194011806244d400880210062060400880210092303c07d84e1020100be0078c18804300c40be8031005e43cc22990ab0092008407d84e100ea319c62e8c5f01d2107434a83990fb6024462b4075805e03a403a803121e6114c855802101f613846488c9d192a107434a83990fb63224048c801103205a42634075805e03a401890f308a642ac01080fb0122368c03a8d9a812300d40df816918b101d6017803121e6114c84d850501f60e6482080751af501267ee8031832600540a98011004203ec2708031184635646a8869500920e646a283fb02d202442638c510312201a048c4e102d205fc0c284c701161ff43d987d70122107406f8d4c809300c40a98d510022308c0c980fb089610f462880491a9900c60c9815301f6073401884470882057c6cd8049a2d2064401bc04d00960a42018c1cd032600540a98021009236bc01b8c5f192a00e40188d7d00fe0cac0bf8185023a024a01bc02102a636bc0178037006235f403f8885038b35ac1dd8daa80930734024802101f600dc0e281931b6a00ec07d8037038a00841dd910d1ae501260e6819303b2078401c804883c300bc01080fb038a0eec6338cd71ae5076601080fb1b6a326401c81c48093008407d8c9d18821d348b492170ffa014463787090092) (ReplayFast.packedGroup 6 0x285c02b831b12da02cc00789e90ece469438e86c10f8e0f941d3848f144d015e018840d005e003c03f848f164e3b4a018c0310bb500be4a182f3091e289c50b802f023e015c4fa402f85e601fc380802e817f1034018829280af005c4b68401081a0f340648a228063015c01840a983e225cc506408f801e13e203fc4690209015e00780350a7202a41cd4043803a010c1798aff00fe015c04e82ae80ff0bcc57f80e700ba0384081885280af1dd4021c01d00ae01fc1fd804304621a0413d809b011e094a04dc0e703ca03ea021c0e9001e00d4021886a80af010c62c80e900ae01ee007899080af007462c804301d2039c03d809b20aa368402e823101c22fe4073803b013a1a044598057204a094a04dc01d18b2010c30785b100ba03a4073807b046203845fc88f30d02121c06781e304a501ee02e8db3046623cc93a90551fc601ec7db409786e642cc05f4089971610244d34081a616227203cc049003901de03c8bb3080a26fa038c043036500e600780358072386439a8f2b1cfe00d4040807101023c5c03b80391c3210e42268f2f0cd2124c01c8e1901023c5c2218f2708fe2642040c03f254200fc90387350072386473f84691e5e15843ab88330ea21f5c79585291e4e026c18884631e5101de03b84691e5e39fc29980391c323c0c01f8f2b085a19443ab8833024e481c7934039807a007404080891e5e01740018fdd1e2e025c4498039088e3ca40c592b302c900e673f801d1fba3c5c01c8f2b042e01c204bce7f007a00740448f2f1fba3c5c01c8f2b042e0644793844100e102261618a0500ed020601e80631fba087a03bc077003a205c57f804f132245a42a79275220e03045e1829d055d01de11280771c3101c60388e190102025c79740819e2e01c470c899100a2149c03b8a6b057e39fc77d8f0d03da03cc3a888310fae05cc0408f29133a119407380e10926022423b91eb1e4d01c64c8821900e23cbc161846d0582019440b825d127e2642038c01700e2264473f8f0303da205c3ab838d10660adc7934071857a39fc7868efb03da17a43ab883310b201c479640978e6a3c5c22682828103377c0b78f0c80ef01dc73f8f170102110c793891b132102066638f1680ef26442a78816808f01dc00c86af0d521ac41668097008e08ca03bc0190d62205c102808080331aa4357807703a6000c2c88597066e04d436f89270032025c17d407789ce165c2c880030d5e1aa4358868d183e36cc083910712361e1c6d0839508ee121409883e10bc609343a783f509ae0c5c002905309d6381c02b8077105225e4486810102123d3c7a88f4d0a4a03d4303838882130efc7a18f5d1302213a080c82900ee3d8c7a58f5f036a130c45a40ff8a362c1a07dc80501c2040a068d019005102fe37786eb17e902f65ab818e8153003c05e80170152123424880d10372101420340a9817a118c22980fd015202f407e8c090b5a0b442ed40bd801e118c07e848d0922034405e80ff11c61fa436a83f31c8e03ec05f840314462ed45c192c9175d03fe0688491091a003c07d8409037102f6235846300860652054c5db1b0e12bc25981b71ffa2402021c0a901d244d407e80431c9e114c84d85050a1602f4080925f140a3f746fc801d042e017455281090fd2034424680ff002e391c046800f01f637c405f8403041a07dc5d841098212043c7d48f991f4a3eac7578fad1caa179c2a08386821f10e4007809b9e4e3cbc73f809b1c3104260078f2a815302f4054410187f640c400e80e9020201740b140bd8212005c0ed81091bf2005c84d85051c9e3f740219219027a1ab412980bd1ab50426052909b0a0a393c6fc8fdd008603f46d89145027a012c026825303a2154c045918b206202f4012877f112904167ee82cc820312cc25886db00fe0fcc1ec40ff892243ca07ed135091a479c281878681f712340688491178a2e2c5158a13179d03ae09680b48153010c0548c2515e5037e8c083f68187267c2048726817f02fc2018a4917522fd45098bec817f28e45cc8be114262f6a04fc529148d01de0078e1080db06dc25640538666014a010c1750019004600e82f3002e1c0400891c31eea425407f8137012d00462c982f3003a005c614806d0022001401088dd009e45a4213406d803a176c0088701165201b486381208023004400b801505e6141c28a850f1215004600b801505e60f3c2738077013e00440ca409f85e6007400b804880ef005c00a82f3022d008e09781c70045003600e807714fe2764006809f151a003c5094077801a2764061897f00ee2a4405f8a6f22820ee452e407793b2463403b40c393b21c14189807780ee29ba04fc0c30e02005c4bf800d013e29fc4ec800f06d6101454485ad0802177a061c00f013e29fc00689d9060a1bbc0e48375017e29bc54885570e2e266c4bf84011c8e075403d801c813f027c05fc9d900ef003431a800f05fe01dc548855723ee1e244a981f112fe210c41380c314ba02fc13f915d0b36391c4e740c3801a0bfc03b8a91001e18d42ab8953108e1e9430e8a7f0e0a20ec3c190390f1225fc42d8a7280ef003403b86ef03ae29fa03bc01712fe003c8ec905114fd0036549800d001e005c4bf89d9038e123c546812f004645f45444023880a0da2006ca931522003423c8a7f0de22764150879f0e66))) (q (q (ReplayFast.packedGroup 6 0x54234803300d2085c01e816d245100f600a841509ce10e42468aa9030e092407c80548067010c247813d006612442738063007e00f4007806480eb00540514063808601a4031804f0fb9010e02181f48073005412d40178802176c00acdf9002a1004054807a802b00e402b801d0466085c82985d50ba637e42ca80a9002e00542de800f13aa0a3c769802f09ce01d44b28ee90d9e3c7478a8541013e03343258f1f02b2029c21c8207013902a602b80a924ea205a054c5ad015202b465a854f002e01448b48595002a015c2c980ab110102b605485ad0a9e005c0289169002a015c05340a9803a015c11940a78baa220407b80ac814b002408a800c80b3000c02c4043814a010a04ec95b03b9025e037800680cb00dc0084055801e003417189ed02e20152030d0951805017e02b825a80b3035447c405782aa00746fc81828033080c8ae4011817a414402b8123003a0c6c004807f20a22e1402b89b9017a2ef4204801d042e003c008809703f22d22008d051170a015c4dc80bd177a1bc42048019001a2c5400880a90b0223e45e0401980ae26e405e8bbd081241445c286f1003a003c0028bc1003247645a4863d014e2dac4f7876b0ce61c343d1879b175a1c8c3c58029079a068458a832d0b7208d41a34019800a2f0402b89b920a22e1405e8bbd001e0bcc00c4057a0a22e1400481c9017a2ef4378800f00ae0bcc1ba879f107e007418d830f177e0dbc5a4405780ae02f45de806108062eb4060840120a22e1400481c900ca168c0ea801d001e42cc3cd903900be08cc077839d03e2027403d826d00b208d40b0406180ca003c01a840f175a015c05c80ba80af41445c28057178207f41a4800c80af007403f800f20a2085c49486f7000a01bc030805701e2077205dc00f006a103c5d69051170a00240e48065017a2ef485982850f46155c3e68bbf1a5a02ea05fc789001102f600b89b9017a10148be8bac817b005c4dc80bf170a0024007836b017a2efa05fc017137200240e3801d001e065c8c6917d05e62d245d68d3d080a43c47f640bd817e2eb401180bb891e2ee2057c16d22b902a614680b10386322c4884021832a0082053c97305564aac10388d30d0e0882050c2ff0679026e2f5857e805b0294016406780521eec1e2405d827e0f0202cc09b003900c60e0810a805f01e400e8c3901b1007e81586450c82091a00cc4091a86069417c4011881226ac58a80b101a245ba004d051001225b400e802f13ea00640f88a17002228ac00f8a17002228ac47f82968033004451585a3142e102400c8a2f0dd2003c4258d3f0ede16043918a0f01b500be00e802f001a07440088009001e28ac4b68409006a10548288a17003228bc444913b22ba41c413a8a0d040208d41208673068a1dac3cd878b219e174487a8a2921b2133c04680bc805f0044004800f145625b42048035082a414450b800f003228bc48887a30e460f344fa913b00ce19cc5064009a0a2285c0048a25003228bc444800f03aa00bc060840f260e1f3c00e808d013a0574879800d03ee20144c88a29014e02bc2439131106a00dc0b38142805f414450b8009144a006451780111456003c51185a1080600d40fe800d098224441a4879d0e6a2d1441089e90aae28b437e81d500be039402e913502f619ac30290630cde04942738ee8801300bc4b69051142e072c0048019145e0044515800f00b200c42488a2d0292256c2ab809713ea0a140588271068a02a204bc51b082a00d2033c0111456003c89d80d3141901661798031892200bc4b680111456414450b80090a4228b2017c011145600c42078a23001e12445168863005d00c601c8009803228bc0088a2b11121004204840312da288c0ea80c10922414450b8031001a136424688e3144e1b4436a905507fa0e9455480590afe00241a29187141901660ad8fcd07f202ec02c845701423372004ca2d0c660d540088a2b003228bc374800f1452019c33889f50012168c3f7808308fa1e6c0cc8096806310040088a2b081225b42488a2d0806288c0608439003228bc007891106921e7c08c87eb107e28a426588e30da61b5424683fd06de289c1d28aa913fe18cc3b6847d05e64c0a017c48d144d006600c873513d10066444802f0032035410e4019945a00644b69051000a00340858a17002228ac2ab8409019201bc38682850062288c4fa80cf8a36256a064c011145600644b68409145a00bc8288a1700ae256c2904057a6164b548158645048d00c60088a2b142e1024290401f88121e8c39183cc80330064379888900c100665169051005e0014006810b142e0044515800f03aa007c200805f1352220c00c80311e0e16fc35186051f4d00c60179051000a007c20089a9003212e402f8a2d001a285c444800f12b6096c9858af304a602341ed89b30c8a091c506401f945a00340858a17002228ac0078035081e288c2d088630aae289c5a2801f00de49bc4ad402f863628b48288a17002228ac179800f000a0034178879f107e0c3c1b789fe802341444a1801122fa288a008c01712da285c0178a2d0dde00c41d38a27080a02cc0e5800f1fda469439082f312b600443d0926f069e09ac1b94031802e25b420280b307c2285c0178a2d0dde072c0078fed234a1c744ad87c724a22532017c017006210345118401005e) (ReplayFast.packedGroup 6 0x17fa009c0030146015c37b885d102d000e2c886f70a1e000c1224011862e015c0b68816801700040058027062e02bc018400b8002002c01680110b2200c48ae8039018e014c05e8080802300b400380010dee001435d86b90cf6189c00180110026021400d82c5211e082c054401384ae004635d86270dee1ae488e819b005a001412d82410cf2021405282c5211e08e489f400d80fa096a005c0010dee00c400c80250489002624980078c52000426b87b50dee00c42b582a50b22001c03684ef00ae0b34055808b00d5001e37b84d700021ed40188df9062e0a9424684ef07da043403c8474800300042cb859100b2015c8298df90dee001400e802f008e13cc0d7800f015a00d403d801500f20082000c00700261a9c26b8011000a003402c84b900821bdc004809d20a2002c00b8001003e2df4016c07d00bd0006000802d0de200440048115001e256c0758b4e802f000408a86270c361814007830506161bbc0b587a30f36299c05a862f0d921d0c81c81a5033e016c0bc809310f2023412b8235006e09bc9258af68017003408a800f0015004e00384d70022003c002800d00b212e402085f500120454828800b800201bc131802d00ca2dec00b400780821bdc002915309e606bc0d8805922361aec48786270d7201a488e849300261c4c099802900120034008806f022a001c7bd84610582002a009d1f1073a03f44f886b300260372020c6f7099a13cc0d881ad0d0a01041ea800f005200d2020c67d0d6e1ae430d809f0ef216d408383fc807315fc0224015802a02ea01bc0150af100c600a8062805b00545e7402b83a2456a014c01500ed008e00a802300e20262011c057005a01040214015807200ec055808b0056013c356804b009a0054017825300ea07448c592e8802f1bc43814001803a005c5c3800f00022e34014868d000a00340188009025e00dc5c580230fda1fc43f387b7104e1ce441d80890aae273c2fe83c50282172c2ce8550804700a400b8b87001200045c691b7082e01241a98961074a00dc5c58061001e0254011878917062cec06585b90d7a15fc8c14049801200045c68037171600a4030800f035a01240088883012a100403180cf01a1012600b80010ffd00de1a78029802e2e1c030800f005245f45c18023001100a65c78b8b001e00045c68017170e218c5c180890dce18cc01489cf104602445af913b012900a60078001171a005c5c388631706155c2d18b070a3602e4004400180c201645c78017170e003c00481c7025e008c5c1917d17160224039806716760d6431b8001160e02c42d180290e3a40e404380830122413c0a5866f16be08d419f400180ce01840078017170e00240118b83011e012455486bd0dfa16e436c805d23020804065800f101612a4252849109de004406b800123e200da024c061001e005c5c3800900462e0c0478aa90d7a16e4405800f0922044c0718049002201fc218408f80c2003c00b8b870012008c0ef406780c2003c00b8b870012008c5c180ff0c7a0c5409b806100b2003c00b8b870012008c5c1917d00e602245c580b100521c7439190391056413c8b782350b02026c12c4017891e019c05f800d0062005c09d864700c2003c050870122fa03145c18b07080a023a050c06701120362033c00900ce2e2c044848f171a05240504067891e01845648b8d018215740048149001e02cc2028029019a019c38f88470e661d8432c8145239e08ba05fc48f017e035406980d997162e34004801700c2003c04a80d105e60ba2069c0bf01aa018400481c7002e04ec323800f01a645f45838b83011f169c7f6871d2072023c0f8830f05dd035603080d5011102fe05f8089017e018406ac405018345f45c140bf82922b240048b8d091a00440028b8f00c2003c2ae80cd108e0ce2050c061001e034200bc48f00c2005c00481c7000a2e3c59d8b8d0dce053c0504017891a004400b800d00c202fc58380b11676003c060401781aa005c5c540d58b7a02242de80bf01aa016404a40d5801a018405f8b0701622cec06a8491001a003c00880c1801204b408a80c081ab2e3c59d8b8d091a00449678008817f034c5c58b3b00c2123c05f8b8c81a71c0406240d18aae1bb4066882d108e4852066c7250e7200a40d290a480b329ac02c404780ae011a064c05724d5031600a9094818700545f240c1838e04e205bc6a5060d014e7e48052815309a405b407980a201e203ec00500ae094c03e80a8817b0eac35e404380862a82044c0430111000e00180ec8103000c040408f8086023a04ac043012902ee02180c28093010c02440b98086054203bc04300ed02de0018666815b000c13940ab808604f2054c0432291029e00180c4814b010c86d40a38006227204fc00305f9027602192408137010c4ce4093800621b2045c0431b610216021832480f3010c8b4406b8006024a034c003105d00ae001802a80cb010c4e0406380861052030c043134d01560528010807f010c03c403d8086076a019c04302ed00be0218c58804b00bc12d8033005e139c021813d00d200ec012842b00d6026c1294025805e13bc6b0808b0096013466784ed008631648c58253004a105405185a900c100ce0218069006608cc161813d08aa2f1c0178db10aa606f2019c043005e021405b402f80ae205c02181db005e)) (q (ReplayFast.packedGroup 2 0x205c01e804f000a073c5ec82150186096a002c25b194e03248514003804600fa000c00109ce000c006800322361bdc35c86bb0016001c00280090b06029405b4009a0a6000c88d8007000a015404b400380220004018800301460eac02c80088023004c008805700b2001c00a85c70925005633f86a500ae) (q (ReplayFast.packedGroup 1 0x15c002803109de4574012825b0076026c12980a7009a0534165400580ae003c01a802900be026c129802f0066014401580de8003000400e80ab0116) (ReplayFast.packedGroup 0 0x30156000400e823107a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31263 : (runProg 6 (evenMask 217) (s31263,get4 s31263 0) p31263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h68 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R Z4984 u76 76),Z949,Z949⟩,⟨Z2030,(R Z5911 u94 94),Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z7052 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4050 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5140,Z1181,Z1181⟩,⟨(R u108 Z2218 108),(R Z6195 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3162 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4466,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5451,Z1411,Z1411⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7504 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z704,Z4765,Z704,Z704⟩,⟨Z1659,Z5707,Z1659,Z1659⟩,⟨Z2753,(R Z6619 u116 116),Z2753,Z2753⟩,⟨Z3561,Z7733,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R Z5011 u76 76),Z977,Z977⟩,⟨Z2107,Z6062,Z2107,Z2107⟩,⟨(R u90 Z3006 90),(R Z7094 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z284,Z4144,Z284,Z284⟩,⟨Z1248,Z5190,Z1248,Z1248⟩,⟨Z2327,(R Z6231 u82 82),Z2327,Z2327⟩,⟨Z3200,(R Z7253 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u90 Z495 90),Z4548,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨Z2541,Z6470,Z2541,Z2541⟩,⟨Z3395,(R Z7532 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),Z4838,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),Z5737,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2814 63),Z6666,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,Z7793,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),(R Z5046 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2144,(R Z6103 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z7127 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4210,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),Z5247,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2367,Z6290,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z7308 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4628,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1499,Z5605,Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6535,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R Z7639 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4874 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R Z5801 u38 38) u102 102),(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨Z2872,Z6889,Z2872,Z2872⟩,Z3666⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3886,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1132,Z5095,Z1132,Z1132⟩,⟨Z2172,(R Z6158 u116 116),Z2172,Z2172⟩,⟨Z3101,(R Z7171 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u68 Z380 68),Z4360,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1370,(R (R Z5283 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7373,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4730,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5655,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6574,Z2700,Z2700⟩,⟨Z3510,(R Z7670 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6955 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R Z4990 u76 76),Z960,Z960⟩,⟨(R u36 Z2049 36),(R Z5943 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2968,Z7062,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R (R Z5157 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u108 Z2225 108),(R Z6203 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3166 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4480 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1415 u26 26),Z5456,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2528 113),Z6423,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R Z7512 u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z712,(R (R Z4804 u38 38) u102 102),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5720 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6630,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3582,(R Z7751 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R (R (R Z5024 u38 38) u76 76) u102 102),Z985,Z985⟩,⟨Z2122,Z6070,Z2122,Z2122⟩,⟨(R u90 Z3010 90),Z7112,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4155 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1260 u26 26),Z5210,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,Z6246,Z2338,Z2338⟩,⟨Z3211,(R Z7261 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4594 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1469,Z5496,Z1469,Z1469⟩,⟨(R u49 Z2545 49),(R Z6495 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R Z7548 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z739 15),Z4851,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,Z5751,Z1791,Z1791⟩,⟨(R u127 Z2834 127),(R Z6690 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,Z7819,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),(R Z5055 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2154,(R Z6115 u88 88),Z2154,Z2154⟩,⟨Z3068,(R Z7134 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),Z4234,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5259 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6311,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),(R Z7313 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4648,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1516,(R (R Z5618 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6543,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7644,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z764 15),Z4882,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R (R Z5806 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2881,(R (R Z6903 u82 82) u88 88),Z2881,Z2881⟩,Z3683⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3980,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1142,Z5101,Z1142,Z1142⟩,⟨(R u108 Z2176 108),Z6166,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3113 108),(R (R Z7177 u82 82) u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u68 Z392 68),Z4424,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1388,Z5297,Z1388,Z1388⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z6374 u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3266 63),(R Z7380 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R Z4739 u76 76),Z671,Z671⟩,⟨Z1620,Z5662,Z1620,Z1620⟩,⟨(R u49 Z2707 49),Z6586,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7688 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4928 u38 38) u76 76) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2006,Z5855,Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z6978,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R Z4999 u76 76),Z966,Z966⟩,⟨Z2066,(R Z6034 u82 82),Z2066,Z2066⟩,⟨(R Z2989 u26 26),(R Z7083 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4116 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1200,(R (R Z5162 u38 38) u102 102),Z1200,Z1200⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6211 u82 82),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3191,(R (R Z7235 u82 82) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z460,Z4510,Z460,Z460⟩,⟨(R u90 Z1424 90),Z5463,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2532 113),(R Z6439 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R Z7518 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z720 u94 94),Z4810,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5725,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2788 86),(R Z6643 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3595,Z7758,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1004 68),(R Z5029 u76 76),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2131,Z6086,Z2131,Z2131⟩,⟨(R u63 Z3023 63),(R Z7118 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4162,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),Z5220,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2343 u111 111),Z6259,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3220,(R (R Z7275 u82 82) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4602 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z5587,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6506 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R Z7553 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z744 79),Z4856,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R (R Z5791 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),Z6698,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,(R Z7831 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5064 u38 38) u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 Z2163 108),Z6131,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3086,Z7144,Z3086,Z3086⟩⟩,⟨⟨Z357,Z4324,Z357,Z357⟩,⟨Z1343,Z5265,Z1343,Z1343⟩,⟨Z2380,Z6334,Z2380,Z2380⟩,⟨(R u127 Z3248 127),(R Z7340 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4684,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5624 u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2645 u116 116),Z6555,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3488,Z7651,Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4902,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1897,(R (R Z5815 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2885,(R (R Z6914 u82 82) u116 116),Z2885,Z2885⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4006,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,Z5120,Z1154,Z1154⟩,⟨Z2180,(R Z6174 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3127 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z4440,Z406,Z406⟩,⟨Z1393,Z5311,Z1393,Z1393⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z6386 u88 88),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u63 Z3273 63),(R Z7423 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4745 u76 76),Z689,Z689⟩,⟨Z1629,(R (R Z5678 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2731 113),Z6594,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R Z7698 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z917,(R Z4935 u76 76),Z917,Z917⟩,⟨Z2016,Z5866,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z6998 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z5005 u76 76),Z971,Z971⟩,⟨Z2084,(R Z6047 u88 88),Z2084,Z2084⟩,⟨Z2997,(R Z7088 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4132,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1204 u22 22),Z5175,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2302,(R (R Z6223 u82 82) u116 116),Z2302,Z2302⟩,⟨Z3196,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4520 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1433 90),(R (R Z5476 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2536 113),Z6458,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R Z7525 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4829 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1758,Z5731,Z1758,Z1758⟩,⟨(R Z2800 u102 102),Z6658,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3613,Z7778,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),(R Z5035 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R Z7122 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,Z5239,Z1280,Z1280⟩,⟨Z2348,Z6270,Z2348,Z2348⟩,⟨(R Z3227 u94 94),(R Z7293 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4616 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5597,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2573 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3439,(R (R Z7565 u88 88) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4869 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1819 36),(R (R Z5796 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2852 127),(R Z6707 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5090,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2167,Z6142,Z2167,Z2167⟩,⟨(R Z3095 u44 44),Z7159,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z376 u4 4),Z4340,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1363,(R (R Z5278 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u112 Z2387 112),(R Z6350 u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3253 127),(R Z7359 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4700,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5644,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6563,Z2665,Z2665⟩,⟨Z3495,Z7656,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z5823,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6948 u88 88) u94 94),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z5131,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6186 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4452,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5440,Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6395 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7491 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,(R Z4750 u76 76),Z693,Z693⟩,⟨(R (R Z1654 u88 88) u94 94),Z5699,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2739 113),Z6603,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3555,(R Z7712 u94 94),Z3555,Z3555⟩⟩,⟨⟨Z939,(R Z4963 u76 76),Z939,Z939⟩,⟨(R Z2025 u111 111),Z5883,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2952 113),(R Z7043 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z4986 u76 76),Z950,Z950⟩,⟨(R u36 Z2036 36),Z5915,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2961,(R Z7054 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),(R Z4072 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z5141,Z1187,Z1187⟩,⟨(R u108 Z2219 108),(R Z6198 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4468,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5452,Z1412,Z1412⟩,⟨(R u113 Z2525 113),Z6411,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R Z7505 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z706,(R (R Z4775 u38 38) u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5717 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),Z6622,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R (R (R Z5021 u38 38) u76 76) u102 102),Z979,Z979⟩,⟨Z2108,Z6063,Z2108,Z2108⟩,⟨(R u90 Z3007 90),(R Z7107 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u86 Z285 86),Z4146,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1256 u26 26),Z5191,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2328,Z6234,Z2328,Z2328⟩,⟨Z3201,(R (R Z7254 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z502 90),Z4550,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1452,Z5487,Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6482 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7535 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4840 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1763 u102 102),Z5738,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2815 63),Z6667,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,(R Z7795 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R Z5048 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2145,Z6106,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7128,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4212,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1330 90),(R (R Z5249 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6295 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3235 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4632,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,Z5606,Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6538,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7640 u94 94) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4875 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R Z5802 u38 38) u102 102),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨Z2875,Z6895,Z2875,Z2875⟩,Z3668⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3962,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1133,Z5097,Z1133,Z1133⟩,⟨(R u108 Z2173 108),(R Z6159 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3107 108),Z7172,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z383,Z4362,Z383,Z383⟩,⟨Z1376,(R (R Z5284 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7374 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4733 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5656,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),Z6575,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,Z7672,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1996,Z5838,Z1996,Z1996⟩,⟨Z2912,(R (R Z6956 u88 88) u116 116),Z2912,Z2912⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R Z4991 u76 76),Z961,Z961⟩,⟨(R (R Z2054 u38 38) u48 48),Z5947,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2977,Z7067,Z2977,Z2977⟩⟩,⟨⟨Z244,(R (R (R Z4088 u38 38) u76 76) u102 102),Z244,Z244⟩,⟨Z1191,(R (R Z5158 u38 38) u102 102),Z1191,Z1191⟩,⟨(R Z2241 u111 111),(R Z6206 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3175,(R Z7228 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),Z4484,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1416 u26 26),Z5457,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2529 113),Z6426,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7514 u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4805,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5722 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6631,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3589,Z7753,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (R (R Z5026 u38 38) u76 76) u102 102),Z988,Z988⟩,⟨Z2125,Z6075,Z2125,Z2125⟩,⟨(R u90 Z3011 90),Z7114,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z300,(R (R Z4156 u38 38) u102 102),Z300,Z300⟩,⟨(R u90 Z1262 90),Z5211,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2340,(R Z6250 u94 94),Z2340,Z2340⟩,⟨Z3214,(R (R Z7262 u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z512,(R (R Z4596 u38 38) u102 102),Z512,Z512⟩,⟨Z1470,Z5506,Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z6498 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7549 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),Z4852,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u127 Z2837 127),(R Z6691 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,Z7828,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1063,Z5058,Z1063,Z1063⟩,⟨Z2155,Z6118,Z2155,Z2155⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),Z4236,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5260,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u112 Z2375 112),Z6314,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3242 63),(R (R Z7317 u88 88) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,Z4652,Z618,Z618⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5619 u38 38) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6546,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z7645,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z766 15),Z4886,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R (R Z5808 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2882,(R Z6905 u82 82),Z2882,Z2882⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3992,(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1150,Z5115,Z1150,Z1150⟩,⟨(R u108 Z2177 108),Z6167,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3116 108),(R Z7178 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z394,Z4426,Z394,Z394⟩,⟨Z1389,Z5300,Z1389,Z1389⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6375 u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3268 63),Z7381,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z677,(R Z4740 u76 76),Z677,Z677⟩,⟨Z1621,(R (R Z5673 u38 38) u102 102),Z1621,Z1621⟩,⟨(R u49 Z2712 49),Z6587,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R Z7690 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z887 u22 22),(R Z4929 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2009,Z5856,Z2009,Z2009⟩,⟨(R u49 Z2927 49),(R Z6985 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R Z5000 u76 76),Z967,Z967⟩,⟨(R u112 Z2076 112),(R Z6035 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2990 u26 26),(R (R Z7084 u88 88) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4118 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1201,(R (R Z5163 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6218 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3192,(R (R Z7238 u82 82) u94 94),Z3192,Z3192⟩⟩,⟨⟨Z470,(R (R Z4517 u38 38) u102 102),Z470,Z470⟩,⟨Z1425,(R (R Z5473 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u113 Z2533 113),Z6442,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u94 94),Z4811,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1712,Z5726,Z1712,Z1712⟩,⟨(R u86 Z2792 86),Z6646,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3596,(R Z7763 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5030 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2133,Z6087,Z2133,Z2133⟩,⟨(R u63 Z3024 63),(R Z7119 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4166,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),Z5221,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2344 u111 111),Z6262,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3224,(R Z7279 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4604 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5589 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R Z6510 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7556 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),Z4857,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R (R Z5793 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6702 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,Z7839,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5066,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 Z2164 108),Z6134,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3092 u44 44),Z7151,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z368,Z4328,Z368,Z368⟩,⟨Z1345,Z5266,Z1345,Z1345⟩,⟨Z2381,(R Z6338 u116 116),Z2381,Z2381⟩,⟨(R u127 Z3249 127),(R Z7343 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,Z4692,Z643,Z643⟩,⟨Z1553,Z5625,Z1553,Z1553⟩,⟨(R u36 Z2655 36),(R Z6558 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3489,Z7652,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),(R Z4906 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R (R Z5816 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2888,Z6922,Z2888,Z2888⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z5122,Z1167,Z1167⟩,⟨Z2181,(R (R Z6178 u82 82) u88 88),Z2181,Z2181⟩,⟨(R u63 Z3128 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4444,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6387 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3291 127),Z7424,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R Z4746 u76 76),Z690,Z690⟩,⟨Z1630,(R (R Z5679 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2732 113),Z6595,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3547,(R Z7699 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z922,(R Z4955 u76 76),Z922,Z922⟩,⟨Z2019,Z5867,Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R Z7006 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z5007 u76 76),Z972,Z972⟩,⟨Z2095,Z6050,Z2095,Z2095⟩,⟨(R u90 Z2998 90),(R Z7089 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨(R Z1205 u22 22),Z5177,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2318,(R Z6226 u82 82),Z2318,Z2318⟩,⟨Z3197,(R Z7248 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z484 u26 26),Z4527,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1435 90),(R (R Z5478 u38 38) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2537 113),Z6459,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7527 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),Z4833,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5733,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2806,Z6659,Z2806,Z2806⟩,⟨Z3614,Z7780,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1046 u22 22),(R Z5037 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2141,Z6095,Z2141,Z2141⟩,⟨(R u127 Z3049 127),(R Z7124 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4182,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,Z5242,Z1287,Z1287⟩,⟨Z2354,Z6278,Z2354,Z2354⟩,⟨(R Z3228 u94 94),(R Z7296 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4618 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R (R Z5599 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6526 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3446,(R Z7581 u94 94),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4870 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),(R (R Z5797 u38 38) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2855,Z6710,Z2855,Z2855⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5091,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2168,Z6143,Z2168,Z2168⟩,⟨(R Z3096 u44 44),(R Z7160 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z377,Z4344,Z377,Z377⟩,⟨Z1364,(R (R Z5279 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u112 Z2390 112),(R Z6354 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3254 127),Z7361,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5650,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2666 36),Z6566,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3496,(R Z7657 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z5827,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6949 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),Z5135,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z6190 u82 82) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4460,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5443,Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6398 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7494 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,Z4756,Z694,Z694⟩,⟨(R Z1655 u94 94),Z5700,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7714 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z940,(R Z4979 u76 76),Z940,Z940⟩,⟨(R Z2027 u111 111),Z5891,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2953 113),(R Z7047 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,(R Z4988 u76 76),Z951,Z951⟩,⟨(R u36 Z2037 36),Z5931,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2965,(R Z7057 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R Z4074 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,Z5145,Z1188,Z1188⟩,⟨(R u108 Z2223 108),(R Z6199 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z6414,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7509 u88 88) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z708,Z4800,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5718 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2775 u22 22),Z6623,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3575,Z7740,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R (R (R Z5022 u38 38) u76 76) u102 102),Z981,Z981⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨Z3008,Z7108,Z3008,Z3008⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4153 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1257 u26 26),Z5192,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2329,(R Z6238 u88 88),Z2329,Z2329⟩,⟨Z3208,(R Z7258 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u90 Z504 90),Z4551,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1454,Z5491,Z1454,Z1454⟩,⟨(R u49 Z2543 49),Z6490,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R (R Z7536 u88 88) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),Z4846,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨(R u63 Z2821 63),Z6670,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3619,Z7799,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),(R Z5050 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2146,Z6110,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7131,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4218 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5251,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6306 u94 94),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3237 63),(R Z7310 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4640,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1504,Z5607,Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7641 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4880,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R Z5804 u38 38) u102 102),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨Z2878,Z6900,Z2878,Z2878⟩,Z3670⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z3974 u76 76),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1135,Z5099,Z1135,Z1135⟩,⟨(R u108 Z2174 108),Z6162,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3109 108),(R (R Z7174 u82 82) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u68 Z386 68),Z4368,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1381,Z5287,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7375,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4736 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R u49 Z2705 49),Z6578,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,Z7677,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,Z5844,Z2002,Z2002⟩,⟨(R u49 Z2914 49),(R Z6971 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R (R Z4993 u38 38) u76 76) u102 102),Z964,Z964⟩,⟨(R u112 Z2064 112),Z6030,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R Z7071 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z247,(R Z4112 u76 76),Z247,Z247⟩,⟨Z1192,(R (R Z5159 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6207 u82 82),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3177,(R Z7229 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R u90 Z1421 90),Z5458,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2530 113),Z6434,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R (R Z7515 u88 88) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z718 u94 94),Z4806,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5723 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6639,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3591,Z7755,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R Z995 u4 4),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2128,Z6078,Z2128,Z2128⟩,⟨Z3012,(R Z7115 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z302 15),Z4158,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1264 90),(R (R Z5213 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2341,Z6254,Z2341,Z2341⟩,⟨Z3215,(R (R Z7269 u82 82) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4598 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,Z5507,Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6502 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z7550 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),Z4853,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R (R Z5789 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6694,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7829,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1075,Z5061,Z1075,Z1075⟩,⟨Z2156,(R Z6126 u94 94),Z2156,Z2156⟩,⟨Z3073,Z7139,Z3073,Z3073⟩⟩,⟨⟨Z353,Z4252,Z353,Z353⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5261,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u112 Z2377 112),Z6322,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3244 63),(R Z7319 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4664,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5622 u38 38) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z6547,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7646,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),Z4891,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R (R Z5809 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2883,(R Z6907 u82 82),Z2883,Z2883⟩,Z3686⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,⟨Z1151,Z5116,Z1151,Z1151⟩,⟨(R u108 Z2178 108),(R Z6170 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3119 u116 116),(R Z7180 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u68 Z397 68),Z4428,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1390,Z5304,Z1390,Z1390⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z6378 u88 88),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u63 Z3269 63),Z7387,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z683,(R (R (R Z4742 u38 38) u76 76) u102 102),Z683,Z683⟩,⟨Z1624,(R (R Z5674 u38 38) u102 102),Z1624,Z1624⟩,⟨(R u49 Z2719 49),(R Z6590 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z7693 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R Z888 u26 26),(R Z4932 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2010,Z5861,Z2010,Z2010⟩,⟨(R u49 Z2930 49),Z6992,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5001 u76 76),Z969,Z969⟩,⟨(R (R Z2079 u100 100) u102 102),Z6038,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2992,(R Z7085 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4122,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1202,(R (R Z5164 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2295,(R Z6219 u82 82),Z2295,Z2295⟩,⟨Z3194,(R (R Z7241 u82 82) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z472,(R (R Z4518 u38 38) u102 102),Z472,Z472⟩,⟨Z1429,(R (R Z5474 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2534 113),(R Z6451 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7522 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z722 u94 94),Z4812,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u36 Z1727 36),Z5727,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u86 Z2794 86),Z6647,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3598,Z7765,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5031 u76 76),Z1023,Z1023⟩,⟨Z2134,(R Z6090 u116 116),Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z7120 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4168,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),Z5236,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2345 u111 111),Z6266,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3225 u94 94),(R (R Z7287 u82 82) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4610 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z5591,Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R Z6518 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,(R (R Z7561 u88 88) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z747 79),Z4858,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R (R Z5794 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6703 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3654,(R Z7841 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5070,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u108 Z2165 108),Z6135,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3093,Z7154,Z3093,Z3093⟩⟩,⟨⟨Z369,(R (R Z4334 u38 38) u102 102),Z369,Z369⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨Z2384,(R Z6339 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7354,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4697,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5636,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2661 36),(R Z6559 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3491,Z7653,Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4909 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1912,Z5817,Z1912,Z1912⟩,⟨Z2899,(R Z6929 u116 116),Z2899,Z2899⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4016 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,Z5127,Z1168,Z1168⟩,⟨Z2187,(R (R Z6179 u82 82) u88 88),Z2187,Z2187⟩,⟨(R u63 Z3138 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4448,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z5432,Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7427,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,(R Z4748 u76 76),Z691,Z691⟩,⟨Z1631,Z5692,Z1631,Z1631⟩,⟨(R u113 Z2733 113),Z6598,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3551,(R (R Z7702 u94 94) u116 116),Z3551,Z3551⟩⟩,⟨⟨Z934,(R (R (R Z4957 u38 38) u76 76) u102 102),Z934,Z934⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5009 u76 76),Z974,Z974⟩,⟨Z2104,Z6054,Z2104,Z2104⟩,⟨(R u90 Z3001 90),(R Z7091 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u86 Z276 86),Z4140,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1208 u22 22),Z5178,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2319,(R Z6227 u82 82),Z2319,Z2319⟩,⟨Z3198,(R Z7250 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u90 Z491 90),Z4544,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1438,(R (R Z5479 u38 38) u102 102),Z1438,Z1438⟩,⟨(R u113 Z2538 113),Z6466,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R (R Z7528 u88 88) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),Z4835,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5735,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 Z2808 63),(R Z6662 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,Z7781,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1048 u22 22),(R Z5040 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2142,Z6098,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1317 90),Z5244,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2355,(R Z6282 u116 116),Z2355,Z2355⟩,⟨(R Z3229 u94 94),Z7299,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4620 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u94 94),Z5601,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6530 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3451,(R Z7633 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4871 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1824 36),(R (R Z5799 u38 38) u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2859,Z6711,Z2859,Z2859⟩,Z3661⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z5093 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2169,Z6147,Z2169,Z2169⟩,⟨(R Z3097 u44 44),Z7162,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z378 u4 4),Z4348,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1366,(R (R Z5280 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2393,(R (R Z6358 u88 88) u94 94),Z2393,Z2393⟩,⟨(R u127 Z3256 127),(R Z7367 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4722,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5652,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2667 36),Z6567,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3498,(R Z7664 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4914 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5830,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2909 u88 88),(R Z6950 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),Z5136,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6191 u82 82) u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4462,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5445 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z6399 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7502 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z695,Z4757,Z695,Z695⟩,⟨(R (R Z1656 u88 88) u94 94),Z5705,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2744 113),Z6615,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R (R Z7715 u94 94) u116 116),Z3559,Z3559⟩⟩,⟨⟨Z941,(R Z4980 u76 76),Z941,Z941⟩,⟨(R Z2028 u111 111),Z5903,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2955 113),(R Z7049 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,(R Z4989 u76 76),Z952,Z952⟩,⟨Z2040,Z5939,Z2040,Z2040⟩,⟨Z2966,Z7058,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),(R Z4080 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1189,Z5146,Z1189,Z1189⟩,⟨(R u108 Z2224 108),(R Z6202 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4478 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R (R Z5455 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2527 113),Z6422,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7510 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z710,Z4802,Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5719 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6626,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3578,Z7750,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R (R Z5023 u38 38) u76 76) u102 102),Z983,Z983⟩,⟨Z2116,Z6067,Z2116,Z2116⟩,⟨(R u90 Z3009 90),Z7109,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4154 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1259 u26 26),Z5209,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,Z6242,Z2330,Z2330⟩,⟨Z3209,(R Z7259 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4592 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1468,Z5493,Z1468,Z1468⟩,⟨(R u49 Z2544 49),(R Z6494 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z7546 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4850 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1770 36),Z5750,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),Z6671,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,(R Z7800 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R u86 Z1058 86),(R Z5054 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2153,(R Z6114 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z7133,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4220 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5257,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2371 u48 48),Z6310,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3239 63),(R Z7312 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4646,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1510,(R (R Z5617 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6542,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7643,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),Z4881,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5805 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2880,(R Z6901 u82 82),Z2880,Z2880⟩,Z3680⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R Z3976 u76 76),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1141,Z5100,Z1141,Z1141⟩,⟨(R u108 Z2175 108),Z6163,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3110,(R Z7176 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u68 Z390 68),Z4422,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1382,Z5292,Z1382,Z1382⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z6371 u88 88),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u63 Z3265 63),Z7376,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R Z4738 u76 76),Z669,Z669⟩,⟨Z1617,Z5661,Z1617,Z1617⟩,⟨(R u49 Z2706 49),Z6579,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,Z7684,Z3522,Z3522⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4926 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2004,Z5845,Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z6972,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z965,(R Z4997 u76 76),Z965,Z965⟩,⟨(R u112 Z2065 112),Z6031,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2987 u26 26),Z7081,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4114 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1199,(R (R Z5160 u38 38) u102 102),Z1199,Z1199⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6210 u82 82),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3186,(R Z7231 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨(R u90 Z1422 90),Z5462,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2531 113),(R Z6438 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R Z7516 u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z719,Z4807,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5724 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2783 86),(R Z6642 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3593,(R Z7756 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z996 u4 4),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2130,Z6079,Z2130,Z2130⟩,⟨Z3018,Z7117,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z4160,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1265 90),Z5216,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2342 u111 111),Z6255,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3217,(R Z7274 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4600 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1473,Z5508,Z1473,Z1473⟩,⟨(R u49 Z2548 49),(R Z6503 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z7551 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z743 79),Z4854,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,(R (R Z5790 u38 38) u102 102),Z1810,Z1810⟩,⟨(R u127 Z2841 127),Z6695,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R Z7830 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1112 86),Z5062,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2159 u44 44),Z6130,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3082,(R Z7142 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z356,Z4320,Z356,Z356⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R u112 Z2378 112),Z6326,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3247 63),Z7324,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5623 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),Z6554,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7649 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),Z4901,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R (R Z5814 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2884,(R Z6910 u82 82),Z2884,Z2884⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,(R (R Z5118 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2179,(R Z6171 u82 82),Z2179,Z2179⟩,⟨Z3124,(R Z7181 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4436 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1392,Z5310,Z1392,Z1392⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z6379 u88 88),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u63 Z3271 63),(R Z7399 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R Z4743 u76 76),Z688,Z688⟩,⟨Z1628,(R (R Z5677 u38 38) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2727 113),(R Z6591 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R (R Z7694 u94 94) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4934 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,Z5862,Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6994,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R (R (R Z5003 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u90 Z2995 90),(R Z7086 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4124,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z5166,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2300,(R (R Z6222 u82 82) u116 116),Z2300,Z2300⟩,⟨Z3195,(R (R Z7244 u82 82) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4519 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1431 90),(R (R Z5475 u38 38) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2535 113),Z6454,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,(R Z7524 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R Z723 u94 94),Z4827,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1737 u38 38),Z5730,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u86 Z2797 86),Z6650,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3602,(R Z7767 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),(R Z5033 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,(R Z6091 u116 116),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7121 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4170,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1277,(R (R Z5238 u38 38) u102 102),Z1277,Z1277⟩,⟨(R Z2347 u111 111),Z6267,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3226 u94 94),(R (R Z7291 u82 82) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4612 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z5596,Z1493,Z1493⟩,⟨(R u113 Z2572 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3437,(R Z7563 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4868 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R (R Z5795 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6706 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3656,(R Z7850 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5072,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u108 Z2166 108),Z6139,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3094 u44 44),Z7157,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4336 u38 38) u102 102),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1362,(R (R Z5277 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u112 Z2386 112),Z6346,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3252 127),Z7356,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4699,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5637,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),Z6562,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3493,Z7654,Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4910 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1918 u102 102),Z5818,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2906 u116 116),(R Z6947 u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4020,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z5129 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2189,(R Z6182 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4450,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1400,(R (R Z5434 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7431 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z692,(R Z4749 u76 76),Z692,Z692⟩,⟨(R (R Z1653 u88 88) u94 94),Z5693,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),Z6599,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z7705 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z935,(R Z4958 u76 76),Z935,Z935⟩,⟨(R Z2024 u111 111),Z5879,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2947 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,(R Z5010 u76 76),Z975,Z975⟩,⟨Z2105,(R Z6058 u94 94),Z2105,Z2105⟩,⟨(R u90 Z3004 90),(R (R Z7092 u88 88) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u86 Z281 86),Z4142,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨Z2326,(R Z6230 u82 82),Z2326,Z2326⟩,⟨Z3199,(R Z7251 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z492,Z4546,Z492,Z492⟩,⟨(R Z1445 u76 76),(R (R Z5480 u38 38) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2540 113),Z6467,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z7530 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z731 15),Z4836,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5736,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2811 63),(R Z6663 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,Z7783,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1051 86),(R Z5042 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2143,(R Z6102 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7126 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4202,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1318 90),Z5245,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2358,Z6286,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7307 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z586 u4 4),Z4626,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1497 u94 94),Z5603,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,Z6534,Z2594,Z2594⟩,⟨Z3452,(R Z7634 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4873 u38 38) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1830 36),(R (R Z5800 u38 38) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2871,(R Z6887 u88 88),Z2871,Z2871⟩,Z3665⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3885,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1130,Z5094,Z1130,Z1130⟩,⟨Z2171,Z6155,Z2171,Z2171⟩,⟨(R u108 Z3100 108),Z7169,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z379 u4 4),Z4352,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1369,(R (R Z5282 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2399 u102 102),(R Z6362 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),Z7371,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4724,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5654 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,Z6570,Z2669,Z2669⟩,⟨Z3501,Z7667,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6952 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R (R Z5139 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6194 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4464,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5447,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z6402,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),(R Z7503 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,(R (R Z4759 u38 38) u102 102),Z702,Z702⟩,⟨(R Z1657 u88 88),Z5706,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6618 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z7717 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z948,(R (R (R Z4982 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨(R Z2029 u111 111),Z5907,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2956 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31263 ok31263)
