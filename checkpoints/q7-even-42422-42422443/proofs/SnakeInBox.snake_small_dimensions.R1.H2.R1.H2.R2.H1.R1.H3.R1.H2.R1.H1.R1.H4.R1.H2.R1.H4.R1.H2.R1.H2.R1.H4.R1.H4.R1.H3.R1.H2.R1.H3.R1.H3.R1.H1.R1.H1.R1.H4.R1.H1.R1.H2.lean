import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 117653516222488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 909832138022010900) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 9002983983354093436978) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 13087801408) (lf 13624500363) (lf 13624500363)) (node (lf 3691405351) (lf 98967723868206) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029675210) (lf 990873288056143880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 9003002015344788996178) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 1008916280780783688) (lf 46732801155093) (lf 46732801155093)) (node (lf 1728707) (lf 16643981396) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 7453367388276404027404) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 990879889489084564) (lf 810733698323546136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679437) (lf 981890277923520576) (lf 1679437) (lf 1679437)) (node (lf 1639371844329750604) (lf 97860561813540) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3227987))) (node (node (node (lf 1204363) (lf 107212048072720) (lf 1204363) (lf 1204363)) (node (lf 1974465) (lf 112160655638556) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 11409285162) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1098997064119550012) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 16107724912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120623129) (lf 12080283700) (lf 8120623129) (lf 8120623129)) (node (lf 12839366271999406669900) (lf 1062942977795899400) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 8658034753)) (node (node (lf 5838675991) (lf 117660831105108) (lf 5838675991) (lf 5838675991)) (node (lf 1026932878448541828) (lf 819754093865517108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941733) (lf 134149814779916) (lf 1941733) (lf 1941733)) (lf 3309867)) (node (node (lf 1269903) (lf 14362001432) (lf 1269903) (lf 1269903)) (node (lf 130305886871693) (lf 9150503904843137646664) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449731119) (lf 1062960569982205988) (lf 7449731119) (lf 7449731119)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 113262784528408) (lf 4630814725) (lf 4630814725)) (node (lf 6863008549520194945170) (lf 9150404801462079504412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 1062957277017636932) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 9002983993249698086980) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 927848737702264884) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 113262180548666) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 945866977925742600) (lf 778331) (lf 778331)) (lf 3293443)) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 1008905279020630068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974503) (lf 945837291111497748) (lf 1974503) (lf 1974503)) (lf 3440961)) (node (node (lf 6509830161) (lf 963869282075574296) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 1008923970718318676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 202318730371180) (lf 129749620326438) (lf 202318730371180) (lf 202318730371180)) (lf 3162467))) (node (node (node (lf 9740205143287027277830) (lf 918841536836894748) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4094074917) (lf 7896125283639350624284) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043081) (lf 15838576735) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443613405) (lf 8117513259410799607882) (lf 16443613405) (lf 16443613405))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 117661166649416) (lf 516143) (lf 516143)) (node (lf 1013431976714764448) (lf 882782497342259212) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440913)) (node (node (lf 33537050976269) (lf 112159850332176) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033081294923) (lf 1116992771199762486) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 115458653700116) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 1315106069256880132) (lf 918839882200645656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133264076883) (lf 778248) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662515) (lf 108863060230186) (lf 16443662515) (lf 16443662515)) (lf 3195253)))) (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 136347495596056) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 1062954525352886292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1098986069003108412) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 13691805772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 112161863598126) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 107756703219720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535)) (node (node (lf 83418980840616371454885892) (lf 112163272949836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 46734143692805) (lf 131956025983066) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 8117450174931155845132) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 270359) (lf 918820090991050776) (lf 270359) (lf 270359)) (node (lf 59929625469003) (lf 8855401031261475225664) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726093) (lf 491556) (lf 15906726093) (lf 15906726093)) (lf 3391829))) (node (node (node (lf 1597587) (lf 1080971122617221136) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 119857237147676) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 12819251250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658034805) (lf 8707773037675025088580) (lf 8658034805) (lf 8658034805))) (node (node (lf 918820095555379332) (lf 878301994572759086) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120705049) (lf 131953475846196) (lf 8120705049) (lf 8120705049)) (node (lf 123709890977997) (lf 891820483057057800) (lf 123709890977997) (lf 123709890977997)) (lf 2105593)) (node (node (lf 12282159239) (lf 136350381572180) (lf 12282159239) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 7379562419573154644020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 8707836057283482812428) (lf 15906676933) (lf 15906676933)) (lf 3522863)) (node (node (lf 1826967) (lf 16643981336) (lf 1826967) (lf 1826967)) (node (lf 130306960629901) (lf 9150548940839411433544) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 15838576676) (lf 16175194287) (lf 16175194287)) (lf 3244381))) (node (node (node (lf 107762072780933) (lf 117660831105048) (lf 107762072780933) (lf 107762072780933)) (node (lf 8929061901273685835922) (lf 7600923335263932383260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426865737) (lf 990900776048754758) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 111063962566726) (lf 2056379) (lf 2056379))) (node (node (lf 9346855575561) (lf 1008913530995081268) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 14093533192) (lf 1827035) (lf 1827035)) (lf 3383707)) (node (node (lf 6107389979) (lf 819734300642705424) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 9150422830154240180278) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 7969795161945964691476) (lf 16712081637) (lf 16712081637)) (lf 3547567)) (node (node (lf 15100813469) (lf 837769590141796376) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222141603906) (lf 1117015860944044116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974509) (lf 13288128550) (lf 1974509) (lf 1974509)) (lf 3178861))) (node (node (node (lf 5033271307) (lf 1008895937198424092) (lf 5033271307) (lf 5033271307)) (node (lf 7852171301) (lf 7896134290838605381660) (lf 7852171301) (lf 7852171301)) (node (lf 136354006221000) (lf 666609712007053320) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754267504860) (lf 120960372670546) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12013723795) (lf 927848738104918074) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 113263388508236) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 76969840787468) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 85837127537679366701088780) (lf 136349106503696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 134150351650836) (lf 15906726091) (lf 15906726091)) (lf 3244363)) (node (node (lf 10847144907794593103878) (lf 981890277923356696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995625029) (lf 134153237331976) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 120957688315946) (lf 16846315699) (lf 16846315699)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1117015860944044056) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1564708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 1098989367538040892) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720907) (lf 1597524) (lf 86321394720907) (lf 86321394720907)) (node (lf 135252682399922) (lf 131953073193006) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332555816989) (lf 118753161674760) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 810733704834072708) (lf 1080976073842098252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681079912863791333380) (lf 6715425586424339398702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 8707754992490189996044) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 188431) (lf 11677319192) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 8855446067257749012544) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218402152652) (lf 13153894436) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 1597464) (lf 1409359877) (lf 1409359877)) (node (lf 92487031301390908245950482) (lf 7084333436405832597532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603593) (lf 778300) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775554777) (lf 129755526299716) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3154239499) (lf 927848737299611694) (lf 3154239499) (lf 3154239499)) (node (lf 1531963) (lf 112162400469046) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 972885277557686280) (lf 121510733389981) (lf 121510733389981)) (lf 17249018081)) (node (node (lf 1677910037) (lf 1008923977362178134) (lf 1677910037) (lf 1677910037)) (node (lf 118211393167559) (lf 8265006135112823734324) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 801722100888141844) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 2214830105) (lf 927837185984806936) (lf 2214830105) (lf 2214830105)) (node (lf 1062970472097464460) (lf 981896874993287244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 990910671452045348) (lf 16040911023) (lf 16040911023)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 3557187605) (lf 8265006121918684200988) (lf 3557187605) (lf 3557187605)) (node (lf 53332287234073) (lf 14094426194) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846250171) (lf 129755660517446) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 900827140072210486) (lf 9731956877) (lf 9731956877)) (node (lf 35738222026781) (lf 12885590080) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695256) (lf 16375513096) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3293449)) (node (node (lf 14698127515) (lf 1116971880478343184) (lf 14698127515) (lf 14698127515)) (node (lf 12101460469257547055112) (lf 7896071254737473241142) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1876169) (lf 107762072190996) (lf 1876169) (lf 1876169)) (lf 3260741)) (node (node (lf 303139) (lf 1008906378532012056) (lf 303139) (lf 303139)) (node (lf 102158438020456222074355730) (lf 105012755791880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 14764703782) (lf 7852679251) (lf 7852679251)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 981870486714220572) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 9395339272) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 129756868477016) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 1080971125435793466) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 801717703512834060) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 121506572230805) (lf 9150404794865009737744) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 9150666026733141884986) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 8117540251321749930004) (lf 16846250187) (lf 16846250187)) (lf 3359055)) (node (node (lf 10994736881380318601250) (lf 918844280247222296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734814781461) (lf 12818939916) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 972875381952970802) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 878304191582781456) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 778278) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 15838576700) (lf 16577880279) (lf 16577880279))) (node (node (lf 112709673787525) (lf 14631329882) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421721) (lf 105565196386356) (lf 3691421721) (lf 3691421721)) (node (lf 53332555767885) (lf 115454224154632) (lf 53332555767885) (lf 53332555767885)) (lf 1958079)) (node (node (lf 810733704834072708) (lf 981897981551394894) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026932878649893058) (lf 9150449847353957941294) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693605) (lf 115458116829196) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 1319063) (lf 12885426200) (lf 1319063) (lf 1319063)) (node (lf 130305886871749) (lf 7896125307828606435400) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 1098986069003108388) (lf 7584211023) (lf 7584211023)) (lf 3277145))) (node (node (node (lf 2483134469) (lf 107215269134360) (lf 2483134469) (lf 2483134469)) (node (lf 133602945179827) (lf 8855247889082935050268) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769431) (lf 13154115652) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114393) (lf 8707809066472044118084) (lf 16712114393) (lf 16712114393))) (node (node (lf 11745239183) (lf 1008913530592428078) (lf 11745239183) (lf 11745239183)) (node (lf 33539064422427) (lf 136351656640566) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304989) (lf 13288128520) (lf 15101304989) (lf 15101304989)) (lf 3162371)) (node (node (lf 5972893717) (lf 1080983770423492698) (lf 5972893717) (lf 5972893717)) (node (lf 118210990497927) (lf 7600959377255090946100) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 972858889278357524) (lf 16040911047) (lf 16040911047)) (lf 3506491)) (node (node (lf 2214797329) (lf 900818886352863256) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 9150666036628746534988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 11408850982) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 878301993364799516) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 7600959364060951412764) (lf 64325524299827) (lf 64325524299827)) (node (lf 103971162662587912732344344) (lf 14967046232) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846266589) (lf 118760812511306) (lf 16846266589) (lf 16846266589))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 3422724115) (lf 3422724115)) (node (lf 1423171021246464028) (lf 131954281152576) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 12987084341976450662432) (lf 666609713080860684) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3260685)) (node (node (lf 14698111115) (lf 98965710602256) (lf 14698111115) (lf 14698111115)) (node (lf 13490512069) (lf 9150449851752004452406) (lf 13490512069) (lf 13490512069)) (node (lf 2040009) (lf 9002893894868871446548) (lf 2040009) (lf 2040009)) (lf 3211591)) (node (node (lf 1400995) (lf 981886979388424216) (lf 1400995) (lf 1400995)) (node (lf 981902380672499858) (lf 107764957872136) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 1062968266563715110) (lf 7718199347) (lf 7718199347)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 16376045746) (lf 8265105201110486532124) (lf 16376045746) (lf 16376045746)) (node (lf 138003542139091) (lf 882786895388639240) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 134156257230956) (lf 1007727) (lf 1007727))) (node (node (lf 46731190509587) (lf 927851487487967304) (lf 46731190509587) (lf 46731190509587)) (node (lf 680003) (lf 136353267253326) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 9395732492) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 121506840682637) (lf 8043708236831480463376) (lf 121506840682637) (lf 121506840682637)) (node (lf 8043708269824413548682) (lf 9150503900445091135552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 108856349081636) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 129204361715851) (lf 1117002666804314136) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076821) (lf 860280997248581652) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724904574675183108148) (lf 111062620389426) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 8633913991695749628042) (lf 119852807913496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 12819005460) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114357) (lf 909834881834975292) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155085) (lf 13423108168) (lf 1155085) (lf 1155085)) (node (lf 7986405427) (lf 100067235512366) (lf 7986405427) (lf 7986405427)) (node (lf 8191345281055680184474) (lf 1098959680723648520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 9003074072938827055186) (lf 2105591) (lf 2105591))) (node (node (lf 46732801187861) (lf 1080973872671359048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 107761535320076) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 990879889489084556) (lf 819740897712504856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 51132458688581) (lf 1008911876090396736) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639370194860933196) (lf 11945787428) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3277139))) (node (node (node (lf 1335435) (lf 963877532305375248) (lf 1335435) (lf 1335435)) (node (lf 1974417) (lf 113260167282716) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 122607492366386) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 108864805060676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918813498284261508) (lf 16644333688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362510361) (lf 117659824472116) (lf 4362510361) (lf 4362510361)) (node (lf 105180088500219139439820828) (lf 11945787400) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8657969249)) (node (node (lf 5838921751) (lf 119859854393428) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 7969939272735994298380) (lf 2007269) (lf 2007269)) (lf 3359023)) (node (node (lf 1564827) (lf 14630469656) (lf 1564827) (lf 1564827)) (node (lf 130306960629957) (lf 963880277192114248) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 14093533220) (lf 16175194347) (lf 16175194347)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 10939432984) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273753084066) (lf 7084387479601361141788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287332425) (lf 1098986074036666436) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056435) (lf 8707854102468317904964) (lf 2056435) (lf 2056435))) (node (node (lf 13892706439) (lf 98966985932852) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 12482936890) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 972888576092618760) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 3959660571) (lf 702640708586242064) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 1080962874132299828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999689) (lf 1098959680723795988) (lf 16711999689) (lf 16711999689)) (lf 3473729)) (node (node (lf 6510092321) (lf 1008905279020367896) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 1117010363385823316) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194349) (lf 13153894438) (lf 16175194349) (lf 16175194349)) (lf 3195235))) (node (node (node (lf 9740205143287027277828) (lf 927848736091652124) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4094074901) (lf 8043699236229295472668) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930377) (lf 16376127604) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058959936815324) (lf 8707836091368343273546) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 123158724870216) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191840) (lf 909804095509135372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457297)) (node (node (lf 51129237020685) (lf 9664364560) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829174317131) (lf 8855446061760190873654) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 118757188632596) (lf 7181262891) (lf 7181262891)) (lf 3424585)) (node (node (lf 10773348927598900822020) (lf 927847081589604376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933972369477) (lf 1826824) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 8707755008982864412714) (lf 16577880275) (lf 16577880275)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 107212047581200) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 1008923970718318616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400518164) (lf 1098983322371915796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 13288128572) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797105876965343236) (lf 13825761358) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633258023) (lf 113261375242286) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 108856349065224) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 83418980840616371656237060) (lf 963882483530252364) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 55531042086981) (lf 131956428636256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 8707745985290935238668) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 270351) (lf 1008892084880637976) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 9150548936441364922432) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177957) (lf 118753161871396) (lf 16175177957) (lf 16175177957)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1116999919636250640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284441139) (lf 123155772080156) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 11946156082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131097) (lf 115461874925636) (lf 8121131097) (lf 8121131097))) (node (node (lf 1171471) (lf 878304193596047406) (lf 1171471) (lf 1171471)) (node (lf 1405158271735988248) (lf 136351522422836) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 15101305051) (lf 909834881834975240) (lf 15101305051) (lf 15101305051)) (lf 2105585)) (node (node (lf 14429642887) (lf 136352529055828) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 7527136372163099492404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 9002983962463372509196) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 1564815) (lf 810743593928343576) (lf 1564815) (lf 1564815)) (node (lf 1062970472097464516) (lf 8265123239698251857992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 16375513124) (lf 16040943823) (lf 16040943823)) (lf 3277149))) (node (node (node (lf 1105927) (lf 119859854393368) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 864776895999770652) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 13557555274) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315739) (lf 115462009143366) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784716) (lf 1080971125033140276) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998013082) (lf 109964048269376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 14496235528) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 10537361555) (lf 864770297587499024) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 9932603412) (lf 1974501) (lf 1974501)) (lf 3178821)) (node (node (lf 12953329809) (lf 864791188308672536) (lf 12953329809) (lf 12953329809)) (node (lf 102157552558725185994768402) (lf 9150593984532266614870) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 13556596774) (lf 17248952557) (lf 17248952557)) (lf 3244397))) (node (node (node (lf 2885804043) (lf 1008913529384468508) (lf 2885804043) (lf 2885804043)) (node (lf 7852171285) (lf 8043708243428550230044) (lf 7852171285) (lf 7852171285)) (node (lf 1117015867454570696) (lf 76968229961736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 137455329968348) (lf 129756465823826) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14161207443) (lf 963877535123947578) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 13690896460) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 882782497342275596) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 6715425569931664982032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233316286277107722) (lf 7527172404258653405242) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 7969939277134040809492) (lf 15906726059) (lf 15906726059)) (lf 3260747)) (node (node (lf 10847144912192639614982) (lf 1008911876090232856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045651) (lf 860268902083624972) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 129753781469226) (lf 16309182643) (lf 16309182643)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 878297594512916496) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 1117024657037197336) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 778276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 14093533244) (lf 16712130791) (lf 16712130791))) (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974220161174) (lf 136351119769646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294605) (lf 129749620129800) (lf 51133398294605) (lf 51133398294605)) (lf 2023647)) (node (node (lf 85771907383428) (lf 1117004870861127756) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 8264952088618760306734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 111060070252556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 778255) (lf 12080021528) (lf 778255) (lf 778255)) (node (lf 59928551661581) (lf 9150593972437638709312) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 945863679390810148) (lf 1957999) (lf 1957999)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 107214061027352) (lf 2483101701) (lf 2483101701)) (node (lf 92487031319405306755432466) (lf 7084360458003596869660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882133) (lf 134155384815676) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130777) (lf 134153572876356) (lf 16712130777) (lf 16712130777))) (node (node (lf 5301985295) (lf 107214061338670) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 117659958689846) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 990899676335603720) (lf 14832853149) (lf 14832853149)) (lf 17249018049)) (node (node (lf 1677910025) (lf 1080981571400237142) (lf 1677910025) (lf 1677910025)) (node (lf 127007486189767) (lf 8855301945472603127860) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958119) (lf 882786895388770324) (lf 1958119) (lf 1958119)) (lf 3211577)) (node (node (lf 2214830097) (lf 1116988373152940056) (lf 2214830097) (lf 2214830097)) (node (lf 1062970472097415308) (lf 1008918473160163404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040714415) (lf 1062968266563715108) (lf 16040714415) (lf 16040714415)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 7852171315) (lf 8855301932278463594524) (lf 7852171315) (lf 7852171315)) (node (lf 66526963769369) (lf 14093639762) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846119099) (lf 134153707094086) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715085) (lf 918841538581725238) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 117660629778496) (lf 33539064504349) (lf 33539064504349)) (node (lf 12986944728738600517664) (lf 990907372917112840) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326217)) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 1477229061188665352) (lf 8043645207327418089526) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16712081609) (lf 7748515297854340235284) (lf 16712081609) (lf 16712081609)) (lf 3293509)) (node (node (lf 319523) (lf 1080963973643681816) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 81370235961352) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 15838576678) (lf 7852679219) (lf 7852679219)) (lf 3375473))) (node (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 1008892084881096732) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 972854491231649800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 134154915053656) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 900825489529700416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 131955086458956) (lf 565315) (lf 565315)) (node (lf 942187) (lf 97865930522636) (lf 942187) (lf 942187)) (lf 3375389)) (node (node (lf 121506572230797) (lf 8265006115321614434320) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314784459) (lf 7527172407557188288576) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 9002983966861419020308) (lf 16846250155) (lf 16846250155)) (lf 3408207)) (node (node (lf 10994736874783047434250) (lf 109956800512024) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158293) (lf 9396019212) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316468) (lf 1062947375842558002) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 900827137522073616) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 102265050841116) (lf 1974447) (lf 1974447)) (node (lf 119311441649815) (lf 882810541734133802) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 16375513148) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120623157) (lf 109963242962996) (lf 8120623157) (lf 8120623157)) (node (lf 53332555767837) (lf 134148203528200) (lf 53332555767837) (lf 53332555767837)) (lf 9445859000902036996286)) (node (node (lf 98966516703364) (lf 1008919579315667022) (lf 98966516703364) (lf 98966516703364)) (node (lf 918844288368394372) (lf 7527172397661583638574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564549) (lf 118756651761676) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 1319055) (lf 13422362648) (lf 1319055) (lf 1319055)) (node (lf 112713566560397) (lf 8043699260418551283784) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 13288128548) (lf 7584210991) (lf 7584210991)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 109964249595928) (lf 4630618117) (lf 4630618117)) (node (lf 133603213615283) (lf 7084369465202851627036) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348761) (lf 945863686705791044) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018073) (lf 9002956971651933814852) (lf 17249018073) (lf 17249018073))) (node (node (lf 13892722831) (lf 1080971124630487086) (lf 13892722831) (lf 13892722831)) (node (lf 67624059232299) (lf 105565599039546) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832738461) (lf 945864778902454280) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 2214797321) (lf 1117012567442522202) (lf 2214797321) (lf 2214797321)) (node (lf 127008023109831) (lf 8265042163909842763828) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1098959680723779604) (lf 16577781959) (lf 16577781959)) (lf 3277117)) (node (node (lf 4362346521) (lf 918833285130780696) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 981897974504915022) (lf 131405532717255) (lf 131405532717255)) (node (lf 202317723713644) (lf 97860561813542) (lf 202317723713644) (lf 202317723713644)) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 864780749122306076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140480991253) (lf 8043681221830785957916) (lf 29140480991253) (lf 29140480991253)) (node (lf 103972048137830297584173080) (lf 14765514844) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 17248985325) (lf 120959835799626) (lf 17248985325) (lf 17248985325))) (node (node (lf 5570207763) (lf 981891933365026870) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 136352327729216) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 7453151215494289850380) (lf 141302345474265) (lf 141302345474265)) (lf 3293453)) (node (node (lf 14698373275) (lf 100065222246416) (lf 14698373275) (lf 14698373275)) (node (lf 14564270279) (lf 9150485880549023481910) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664420122824) (lf 108861583835156) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3227975)) (node (node (lf 1466531) (lf 1008908577555300376) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 107758515421192) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 97867943788586) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751380) (lf 8265123215508996046876) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439131) (lf 909808493555515400) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 8117540285406610391122) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 109964249694280) (lf 29139004497941) (lf 29139004497941)) (node (lf 1614019) (lf 14362001492) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 972854491232043020) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 121506572181645) (lf 8265069165716397735952) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634004080183119200394) (lf 8855365002464456196160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722662989) (lf 311332) (lf 62129722662989) (lf 62129722662989)) (lf 3539279)) (node (node (lf 837765199679471754) (lf 112155823800344) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610181) (lf 105013293056020) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087123332661300) (lf 118759201898546) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 123151745450008) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 9932890132) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547829) (lf 13153894460) (lf 16443547829) (lf 16443547829))) (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691307031) (lf 102266258800686) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029675162) (lf 2550431752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 9003002018643323879512) (lf 2105583) (lf 2105583))) (node (node (lf 83417800140907063963435012) (lf 1117002671837872200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 46734412161093) (lf 131955757547606) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 7748515293456293724172) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 990878240020267148) (lf 837755296490422296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928551710789) (lf 1080969471202066496) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329701452) (lf 972875381952888868) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 3293523))) (node (node (node (lf 1597579) (lf 981891930814890000) (lf 1597579) (lf 1597579)) (node (lf 16174817425) (lf 10469670940) (lf 16174817425) (lf 16174817425)) (node (lf 8191327264458147414166) (lf 882810542271004722) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379338) (lf 16644595832) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120705077) (lf 119858847760436) (lf 8120705077) (lf 8120705077)) (node (lf 12839366271999406604316) (lf 491528) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8657969217)) (node (node (lf 12282159251) (lf 123158389325908) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 8855256909476329340980) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 9002956940865608237068) (lf 1876165) (lf 1876165)) (lf 3457327)) (node (node (lf 1237135) (lf 15033171992) (lf 1237135) (lf 1237135)) (node (lf 121509793800333) (lf 1117002666804412488) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 14496235556) (lf 16175194343) (lf 16175194343)) (lf 3178845))) (node (node (node (lf 13221601413) (lf 13086916632) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 9150422815860589019164) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769429) (lf 909835982755938374) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 9003002007648207601732) (lf 2056427) (lf 2056427))) (node (node (lf 13892968591) (lf 963877534721294388) (lf 13892968591) (lf 13892968591)) (node (lf 855786745484361882) (lf 123157785346106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 990902974870536200) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 6107144219) (lf 9663873040) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 8855446060660679245876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040039) (lf 93468420816916) (lf 2040039) (lf 2040039)) (lf 3506497)) (node (node (lf 10805813393) (lf 1080962874132037656) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1008926169741606996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 945863679390810150) (lf 16175194349) (lf 16175194349)) (lf 3309923))) (node (node (node (lf 1812045835) (lf 107212853379100) (lf 1812045835) (lf 1812045835)) (node (lf 7852236853) (lf 8265060165114212745244) (lf 7852236853) (lf 7852236853)) (node (lf 123159866687688) (lf 16375513183) (lf 123159866687688) (lf 123159866687688)) (node (lf 140754267570412) (lf 8707854105766852788298) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 12013707411) (lf 900827140340645946) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 131954818023496) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 9395535884) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065)) (node (node (lf 51131384569877) (lf 123154966773776) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385855918146) (lf 9150593966940080570422) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 120956211920916) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 56628540203047) (lf 105558753935384) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327403610195) (lf 115461539381256) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 115460130095146) (lf 16577880243) (lf 16577880243)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287698908119056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 1117010363385823256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 122607492284452) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 13556596796) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797112474035109892) (lf 13826023502) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968418967) (lf 11677630510) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817045) (lf 294920) (lf 53332555817045) (lf 53332555817045)) (lf 2056431)) (node (node (lf 99516339626131) (lf 981896882039767116) (lf 99516339626131) (lf 99516339626131)) (node (lf 46734412128261) (lf 136354475212896) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 9002893890470824935436) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 778273) (lf 1080949679992307736) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 8265123235300205346880) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177933) (lf 134148203708452) (lf 16175177933) (lf 16175177933)) (lf 3359063))) (node (node (node (lf 1089541) (lf 107212852920344) (lf 1089541) (lf 1089541)) (node (lf 92484965266054652776169490) (lf 131951865233436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 108858027065404) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259515480) (lf 118760409858116) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3154255887) (lf 900827139535339566) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058061565976) (lf 105565330604086) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 123709890977949) (lf 13153894408) (lf 123709890977949) (lf 123709890977949)) (lf 2105569)) (node (node (lf 14429905047) (lf 981902377450422358) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 7600923348458071916596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8707854071681992327180) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 8191210140627507527822) (lf 819750793317302296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 990904631520952460) (lf 9150593976835685220424) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 972892974139195428) (lf 16040943791) (lf 16040943791)) (lf 3293533))) (node (node (node (lf 2617319431) (lf 123158389325848) (lf 2617319431) (lf 2617319431)) (node (lf 4094074931) (lf 7896071240443822080028) (lf 4094074931) (lf 4094074931)) (node (lf 66526426865689) (lf 13556768842) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315707) (lf 118760544075846) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784712) (lf 878304194132918326) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9224227823600260169882) (lf 112163071557696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 14764703752) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 10537361547) (lf 918813493921251344) (lf 10537361547) (lf 10537361547)) (node (lf 48933166964745) (lf 7600923349557583544374) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711983305) (lf 972858889278554132) (lf 16711983305) (lf 16711983305)) (lf 3195205)) (node (node (lf 15100813457) (lf 900819985864507416) (lf 15100813457) (lf 15100813457)) (node (lf 102158438002440724053245970) (lf 9150666044325327929434) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105585) (lf 14093533222) (lf 2105585) (lf 2105585)) (lf 3260781))) (node (node (node (lf 2885902347) (lf 1080971123422527516) (lf 2885902347) (lf 2885902347)) (node (lf 33538661720085) (lf 8265069172313467502620) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354476007624) (lf 882782497342062600) (lf 136354476007624) (lf 136354476007624)) (node (lf 140753864851676) (lf 134154512400466) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 12013756563) (lf 981886984287633466) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705601568) (lf 117661435084876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942181) (lf 9395552268) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 85837127663781805736280076) (lf 7379508356586416799760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 8117513229723985657876) (lf 16040943819) (lf 16040943819)) (lf 3293515)) (node (node (lf 1400875) (lf 1080969471201902616) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 882810539720867852) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 134151828045866) (lf 2007157) (lf 2007157)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 878300893047848976) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 95667980976156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 134155384815652) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 14496235580) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093899) (lf 14362894422) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682399894) (lf 100067638165556) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398294557) (lf 134148203511816) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 98966516703378) (lf 113262784577614) (lf 98966516703378) (lf 98966516703378)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 8117477196528920117260) (lf 7852630117) (lf 7852630117)) (lf 3260711)) (node (node (lf 86441664369572614215221262) (lf 12214255640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625468941) (lf 9150666030031676768320) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211051) (lf 972885277557686308) (lf 7584211051) (lf 7584211051)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 107214597963800) (lf 4630585349) (lf 4630585349)) (node (lf 102816619602099) (lf 7600869292068403839004) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106603545) (lf 13153894463) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018101) (lf 7969939303522319876164) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956875) (lf 963877534318641198) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487963) (lf 123157516910646) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305037) (lf 1062957271447273480) (lf 15101305037) (lf 15101305037)) (lf 17248952545)) (node (node (lf 1677893641) (lf 1117010368419266646) (lf 1677893641) (lf 1677893641)) (node (lf 113812943986823) (lf 9150449850652492824628) (lf 113812943986823) (lf 113812943986823)) (node (lf 2023655) (lf 9932406804) (lf 2023655) (lf 2023655)) (lf 3277113)) (node (node (lf 4362346525) (lf 819754091852234776) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 1117004865827668044) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1098997064119549988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 878297595318222876) (lf 13355901063) (lf 13355901063)) (node (lf 33538661834789) (lf 9150449837458353291292) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426767385) (lf 14497079384) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846332141) (lf 9003074066341757288518) (lf 16846332141) (lf 16846332141))) (node (node (lf 87970662170764) (lf 927848737836482614) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221977629) (lf 119859653066816) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 1098993765584617480) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178765)) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 1477229061188648968) (lf 8265006136212335362102) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2040049) (lf 7969876226739257507860) (lf 2040049) (lf 2040049)) (lf 3342661)) (node (node (lf 352291) (lf 1116992771199516696) (lf 352291) (lf 352291)) (node (lf 133605092909203) (lf 6375653384) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896947) (lf 16375513126) (lf 7986896947) (lf 7986896947)) (lf 3441009))) (node (node (node (lf 11476770955) (lf 12080930868) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 1080949679992766492) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 1062926485121237000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 129757136912476) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 136353133035596) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 882782497342455820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 88521223348365) (lf 7527172381168909221904) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314800843) (lf 9150485886046581620800) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 9003001981259928535060) (lf 15772246187) (lf 15772246187)) (lf 3440975)) (node (node (lf 10994736881380117200906) (lf 963880277192015896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133264076869) (lf 945860934504169484) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724918087124272185396) (lf 1098976173398392882) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 918841536031588368) (lf 1335431) (lf 1335431)) (node (lf 16174669969) (lf 105563585773596) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415255) (lf 891806191083634730) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1098993765584617532) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 15033983072) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362526745) (lf 112162266251316) (lf 4362526745) (lf 4362526745)) (node (lf 53332555702301) (lf 882798990016725000) (lf 53332555702301) (lf 53332555702301)) (lf 8658034801)) (node (node (lf 1237015) (lf 1080977173353726030) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 7084369478396991160372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 120955675049996) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 1564833) (lf 13690830872) (lf 1564833) (lf 1564833)) (node (lf 130306960629963) (lf 8265060189303468556360) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449960527) (lf 1062958370958917668) (lf 7449960527) (lf 7449960527)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 112161125400600) (lf 2483200005) (lf 2483200005)) (node (lf 133603213631667) (lf 8264961085922410414108) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882121) (lf 972885278027612228) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284696) (lf 8117540277710028996676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11745222795) (lf 900827139937992756) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 109963645616186) (lf 67623924949035) (lf 67623924949035)) (node (lf 1008927827197264028) (lf 1098987168514752520) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3219847)) (node (node (lf 5972893705) (lf 1080987068958376032) (lf 5972893705) (lf 5972893705)) (node (lf 8486466157489772093634) (lf 918833285667848244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712081639) (lf 882786895388786708) (lf 16712081639) (lf 16712081639)) (lf 3350935)) (node (node (lf 6509830169) (lf 927840484519739416) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998051014) (lf 8855419053356566134862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723052) (lf 11945787430) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 900809546141335580) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987412517) (lf 8265042150715703230492) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509769) (lf 14764728412) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985309) (lf 129755928952906) (lf 17248985309) (lf 17248985309))) (node (node (lf 5570256915) (lf 1008913531129298998) (lf 5570256915) (lf 5570256915)) (node (lf 516155) (lf 112163608428616) (lf 516155) (lf 516155)) (node (lf 123709890961569) (lf 81373255860236) (lf 123709890961569) (lf 123709890961569)) (lf 3326221)) (node (node (lf 8043618171440365453450) (lf 105562780467216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14564270277) (lf 8265060179407863906358) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 111060607123476) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 1315079680977813508) (lf 1116994970222805016) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1089990970752647314) (lf 111063492804616) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 11408998442) (lf 16846332147) (lf 16846332147)) (lf 3539313))) (node (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (node (lf 16376045716) (lf 9150566931048665137180) (lf 16376045716) (lf 16376045716)) (node (lf 138003542139083) (lf 9932275720) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 8707836095766389784658) (lf 909407) (lf 909407))) (node (node (lf 46731190542357) (lf 963880284506996808) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 15033172052) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1062926485121630220) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 720662262378037388) (lf 981863889644453904) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 9150512907644345892928) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639371844329750628) (lf 882798990016725028) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162451)) (node (node (lf 1053944579064422562) (lf 1117004865827602456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972254741) (lf 122605479100436) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114419) (lf 120958225186866) (lf 16712114419) (lf 16712114419)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 131948912214040) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 945860935041040404) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498612) (lf 1062957271447273532) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42333143932933) (lf 13691543628) (lf 42333143932933) (lf 42333143932933)) (node (lf 7986405415) (lf 105564793733166) (lf 7986405415) (lf 7986405415)) (node (lf 9224371956933029609626) (lf 93461307228168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 9003074076237361938520) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840614172431630340) (lf 927853686511222860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 55531042054213) (lf 136353804124246) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892515) (lf 7969876222341210996748) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 990879889489035404) (lf 864776894657298456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 42336231399437) (lf 1116998268757901376) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 1098976173398310948) (lf 16175177963) (lf 16175177963)) (lf 3342675))) (node (node (node (lf 1335443) (lf 1008913528579162128) (lf 1335443) (lf 1335443)) (node (lf 131954281660560) (lf 117658213859356) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 891810589130145842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147509) (lf 8117477227315245695044) (lf 8121147509) (lf 8121147509))) (node (node (lf 918820095354028164) (lf 878300895061114926) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120606745) (lf 123157382692916) (lf 8120606745) (lf 8120606745)) (node (lf 12839352759550854397980) (lf 118753161871368) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 8657838145)) (node (node (lf 14429642899) (lf 131954482479188) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 9150404814656219037748) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 8117540246923703418892) (lf 16443613413) (lf 16443613413)) (lf 3506479)) (node (node (lf 1564823) (lf 16107044888) (lf 1564823) (lf 1564823)) (node (lf 130305886822541) (lf 8265105225299742343240) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 14764703780) (lf 16175194319) (lf 16175194319)) (lf 3195229))) (node (node (node (lf 13221666949) (lf 117658683621400) (lf 13221666949) (lf 13221666949)) (node (lf 8929061900174174208146) (lf 7527136358968959959068) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287332377) (lf 13288333382) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056411) (lf 9003074065242245660740) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 981891933230809140) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078634) (lf 131953878499386) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 1062960569982205960) (lf 1843423) (lf 1843423)) (lf 3482023)) (node (node (lf 3959644179) (lf 810727101253746704) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 7084387493895012302902) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 97866467393556) (lf 1892553) (lf 1892553)) (lf 3522881)) (node (node (lf 12953329821) (lf 1116991671687872536) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 1080983764853276756) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974511) (lf 1098986069003108390) (lf 1974511) (lf 1974511)) (lf 3342691))) (node (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 3557072917) (lf 9150503880653881835548) (lf 3557072917) (lf 3557072917)) (node (lf 136354476007638) (lf 1098993770618060882) (lf 136354476007638) (lf 136354476007638)) (node (lf 140754267570396) (lf 118761349382226) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 14161191059) (lf 918841538850160698) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 136352864600136) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909216) (lf 1062926485121433612) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833)) (node (node (lf 51131384569869) (lf 131951059927056) (lf 51131384569869) (lf 51131384569869)) (node (lf 99739700883462732043010058) (lf 9150666024534118629430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 129752305074196) (lf 16846266603) (lf 16846266603)) (lf 3195211)) (node (node (lf 10846928735012479320070) (lf 963875879145439256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933972369429) (lf 120959097602056) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 118758665027626) (lf 16846315731) (lf 16846315731)) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 1080987063388209176) (lf 11745452175) (lf 11745452175)) (node (lf 103366625961301253300994070) (lf 14965768228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 1062960569982206012) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461060) (lf 1335380) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 104465887019158) (lf 123156980039726) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332555817037) (lf 115454224138248) (lf 53332555817037) (lf 53332555817037)) (lf 2056383)) (node (node (lf 99516339626117) (lf 1008918479804039244) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926090784102505085681668) (lf 136355548954736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 108861046964236) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 221199) (lf 1116978477548142616) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 8855419045659984740416) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906676941) (lf 909834881834975268) (lf 15906676941) (lf 15906676941)) (lf 3408215))) (node (node (node (lf 872488965) (lf 1335320) (lf 872488965) (lf 872488965)) (node (lf 92487031319406406334308386) (lf 136349911810076) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332287348821) (lf 1564732) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130805) (lf 120959433146436) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301739535) (lf 918841538044854318) (lf 5301739535) (lf 5301739535)) (node (lf 1405189058732654616) (lf 109963377180726) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 14832853197) (lf 945863679390810120) (lf 14832853197) (lf 14832853197)) (lf 2105537)) (node (node (lf 963870385950048390) (lf 981902379597906006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768159698950) (lf 864790090139303988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 9003074034455920082956) (lf 7986798631) (lf 7986798631)) (lf 3227955)) (node (node (lf 1318945) (lf 864786790262095896) (lf 1318945) (lf 1318945)) (node (lf 1062962225558880396) (lf 8265069198701746569292) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 1098993765584617508) (lf 16040911055) (lf 16040911055)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 136352529055768) (lf 4764803079) (lf 4764803079)) (node (lf 3557187621) (lf 8043645193033766928412) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769417) (lf 990902981514461258) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250203) (lf 120959567364166) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971768328) (lf 878307492667850806) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35738222026805) (lf 113262583201856) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 15838576648) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 12550643867) (lf 1008885487810838544) (lf 12550643867) (lf 12550643867)) (node (lf 48933166948361) (lf 864791189650931766) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040037) (lf 1098959680723976212) (lf 2040037) (lf 2040037)) (lf 3227973)) (node (node (lf 15101075617) (lf 927841584031383576) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020455122562727954) (lf 9150666047623862812768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 14496235558) (lf 1990771) (lf 1990771)) (lf 3342701))) (node (node (node (lf 5033517067) (lf 1116999920441557020) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299813) (lf 9150512887853136592924) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 909804095508938760) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 120960775323736) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922720) (lf 119860458373196) (lf 140750441922720) (lf 140750441922720)) (node (lf 876647) (lf 93467883945996) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 86322065875085) (lf 8264952072126085890064) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 8855446063959214129210) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 9002956945263654748180) (lf 16040943787) (lf 16040943787)) (lf 3342667)) (node (node (lf 58827831894059) (lf 1116998268757737496) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 9395757068) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 11945869362) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 878301992559493136) (lf 1597573) (lf 1597573)) (node (lf 1581231) (lf 98966515908636) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 1564710) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 14764703804) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720901) (lf 14631067738) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362526773) (lf 102266661453876) (lf 4362526773) (lf 4362526773)) (node (lf 51133398229021) (lf 107756703236104) (lf 51133398229021) (lf 51133398229021)) (lf 1958111)) (node (node (lf 98966046916740) (lf 963883583041880142) (lf 98966046916740) (lf 98966046916740)) (node (lf 112713432342661) (lf 9150404811357684154414) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 8707773006888699510796) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 1319067) (lf 12482723864) (lf 1319067) (lf 1319067)) (node (lf 121509793849541) (lf 918844280784126024) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 1062957271447273508) (lf 7584211047) (lf 7584211047)) (lf 3211609))) (node (node (node (lf 1409392645) (lf 107214866432024) (lf 1409392645) (lf 1409392645)) (node (lf 100617462112403) (lf 8264952078723155656732) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348809) (lf 13154902084) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956283609) (lf 8117513256112264724548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731956871) (lf 981891932828155950) (lf 9731956871) (lf 9731956871)) (node (lf 67624059232307) (lf 131953610063926) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890863261) (lf 1098986069003108360) (lf 123709890863261) (lf 123709890863261)) (lf 17248821441)) (node (node (lf 48929945329673) (lf 1008926176385433690) (lf 48929945329673) (lf 48929945329673)) (node (lf 127008023060679) (lf 7527172400960118521908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892551) (lf 945837291111481364) (lf 1892551) (lf 1892551)) (lf 3359035)) (node (node (lf 6509830173) (lf 864790088797028376) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 8265123241897275113548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 882798990016725030) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 108861718642823) (lf 878300893853155356) (lf 108861718642823) (lf 108861718642823)) (node (lf 33538661834773) (lf 7527172387765978988572) (lf 33538661834773) (lf 33538661834773)) (node (lf 103972048137830297584173128) (lf 14496292952) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846332125) (lf 115462277578826) (lf 16846332125) (lf 16846332125))) (node (node (lf 1204243) (lf 107214598209590) (lf 1204243) (lf 1204243)) (node (lf 1423172670715281460) (lf 123158187999296) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 12987084341976450695200) (lf 1062968266563715080) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244301)) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125765) (lf 8855301946572114755638) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974473) (lf 8117450179329202356244) (lf 1974473) (lf 1974473)) (lf 3162439)) (node (node (lf 417827) (lf 864793387331960856) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 97862910623752) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332403) (lf 1098993765584617510) (lf 8255332403) (lf 8255332403)) (lf 3457393))) (node (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 12148162708) (lf 8043744272225569259548) (lf 12148162708) (lf 12148162708)) (node (lf 121510733439179) (lf 81366276538376) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 134155183489116) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074131) (lf 918844288233209928) (lf 46730922074131) (lf 46730922074131)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 909804095509331980) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 121506840682645) (lf 9150503874056812068880) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478226456770) (lf 8855355995265201438784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224444023324234301610) (lf 4026843172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359)) (node (node (lf 129205167055019) (lf 1008916274136809496) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672078421) (lf 122605478903828) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434528969722038816768052) (lf 107764085456946) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 927848735286345744) (lf 1597575) (lf 1597575)) (node (lf 1581201) (lf 109961632350236) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 12819185706) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 990910671452045372) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 16107462768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8120705079) (lf 113261777895476) (lf 8120705079) (lf 8120705079)) (node (lf 51132995575837) (lf 11408850952) (lf 51132995575837) (lf 51132995575837)) (lf 8658034785)) (node (node (lf 3691192343) (lf 1117005970372755534) (lf 3691192343) (lf 3691192343)) (node (lf 1026930679425286276) (lf 7379517383576880857140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 129751768203276) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 1269911) (lf 688152) (lf 1269911) (lf 1269911)) (node (lf 121509793849485) (lf 8855355999663247949896) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 13556596772) (lf 7449927727) (lf 7449927727)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 112163272884248) (lf 4630683653) (lf 4630683653)) (node (lf 133602945163411) (lf 8855256896282189807644) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106505241) (lf 990899682979577924) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056315) (lf 8707836088069808390212) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 918841538447507508) (lf 13892706443) (lf 13892706443)) (node (lf 67623924883483) (lf 112162668904506) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 13556596744) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 84628054144109948558278664) (lf 1117015865977405536) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7896134315035445444742) (lf 8265060178308352278580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128777) (lf 9932423188) (lf 16175128777) (lf 16175128777)) (lf 3375425)) (node (node (lf 4362346513) (lf 98961684070424) (lf 4362346513) (lf 4362346513)) (node (lf 999912930287337614) (lf 8855446074954330406990) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 202318730371182) (lf 491558) (lf 202318730371182) (lf 202318730371182)) (lf 3539297))) (node (node (node (lf 9740205143286557491204) (lf 900827138327379996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412501) (lf 918820091528314908) (lf 64324987412501) (lf 64324987412501)) (node (lf 136904298930391) (lf 15839256684) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248919773) (lf 134153975529546) (lf 17248919773) (lf 17248919773))) (node (node (lf 5570453523) (lf 1080971125167358006) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 13422461000) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 7969660049559096819724) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375377)) (node (node (lf 1286173) (lf 109960827043856) (lf 1286173) (lf 1286173)) (node (lf 118760746303684) (lf 9150512902146787754038) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 7748542319452104507412) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 1315106070263537698) (lf 900825483422728216) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8929206034056095482002) (lf 1564680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 107763548586026) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 8855446047466539712540) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 945837291111350280) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 9002984000946279481426) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46730922074117) (lf 981894683016511560) (lf 46730922074117) (lf 46730922074117)) (node (lf 1663171) (lf 16107044948) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1098955282677465100) (lf 1876131) (lf 1876131)) (lf 3473695)) (node (node (lf 8117288054694580748428) (lf 10469212184) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 963875879145603136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144652) (lf 11408850980) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195219)) (node (node (lf 1053937981793255562) (lf 1117005965339246616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610133) (lf 882810540257738772) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 129754318340146) (lf 16443662517) (lf 16443662517)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc63f786f08dfb1bf40ca4f79807e0c4a3c9c7bd0f25350e3a987e49a7b34f46a14f77841e01e40ff4f7583b6192432182488183030405e802a9ee73c247b0431385e60c4a7b8c4bf0d4e13527b7c6a7088e126c07e8f611e123da26e2cdc507ca0ffc1fd8d529edb0b447b54dc59b8a0fcc1f78d549b8b35ac2038e349a83191c259866687b70c041ed4d3d9a7a35042038dc49a7b0fcc1f78d3c9ed7126c7af4f69836a0b440a1816a9ecf0fcc71b41898d3e130c7b283c70f361e743fe87f90f661e3c7a1818908211be63a486f89ebf070c7af4f65829219041e384729ec7192416344d9897e13622d2c44d088a10cc50545a38b4a168c28947ed8fde1fb27b0c4bf036e126c26a4b89970a2e241e38b8e9c3b356472083e71c75375e6ba8e4507e23a026e3c6830d16198a1edc5eb07b52b265648a2e9a87350c6eb83f11b8d353e6a78e1d07e238221edc0f107b53d7e25f86a709aa3bac1764ac995b60b445644f5d80863ac275fc0451d7d0b2617282c886430e5c1904f5b81ce0f727acc4cb098e119a7abc6850aca19a2118c1d704613d5618080e707b53d4e32482c89ea31abc1774ea586020f6a368c7b10da13a3e34a86931d1d1c8e75287229a5b02b41064d17838a12ec68442cb85ca0b2a68ac2e50c920b2a684c14f030534062ba808104012eb62d885ad0a250c3e179830e974f075403381f489cf1ad42734b3588aa2e9a593c441087610fc5d64b1d827a04d466f49d585320a6c4fe49c7938e275468483851a5927564e389d50706342a4eac389138f345c68a838f1a0126d64ea89b5138e2c741548b26938f0a741508b34936b27544e389b5053e26da390c2f70ac61c847a64e4387160e1c7214f4f80763d2a7a6c1d500de07d27a5c51706291d4e3d887529e93036c01e827307e63aec75a81068ddb1ec43764f478b9a171c34d4f45820605aa7a1c44509a93d0617186b7039e0bba79fc6b709c93cf635786689e771ee479cc7d90fae16fa79bc59b05c202b41054f35897e1a8c26b4f338a2a160a798c5190ac207540338ecb03e63cbe38d87049e5b3c14354869a9e4f1adc7934f2b842a01ec062837a9e5301bc0f9472b8fea1caa793c4c7039e139a792c0bb01a93c8e791851d0a32391a791cd970a2a3662790cf211c62146c73c4f218a2a145c7194f1f8d9a1d3278ec035005e340a78dc03506213c66716838f1cdd08fe0158e9d047e0a4a78bce2d0726346a78ac07706f13c4e0a8814d06f13c462658e9f0056052c0d64f0f8ffa1c8a786c19d03560352785c4bf09ae05a4784c7b50deb1fe437a4f078d4612fc2cc83b90b7e3a943b84f058c8a190c2894aef89222bba054c56d0b690296052801101513c0e03b837a9e033bfc7188ef71c493bfe77f8387070a347a77fce5d0726344a77ec57106f60ddc011864b0a253bee6568ccf070a32fa0c7c18f01953be632384b30cd13bde1c683851a050f0626680c507813bd603b837c9de732b4667839318e13bc67788e310722347a778c38f072a340a777cd1d1cea0e4c7174eed8a4215a42c84eeb8e8a1eee3de87ba9dd3010c754802a9dcf19040a482c09dcb132417286530d353b8e2f580f10489061e2ed85130c26181a0c2c185032e061a770c25f080e03640844edf8a6201441964edd83c23b6e02e8ed98e0e1b363fb86cc9daf1aac3314ed582f6029a769c7cb0e113b461ca85829d9f1aec3a54ecd880a17e2765c1d10072078a764c3110b061d3c3e5c7e90f953b1e13785f88d871d4c3618ec58e1a0782761c621025a0a4a3b2c7650fea1d2a18fc02500220c7a760c51b007e101c18a4ebf874a0c8275ec3f301b6042275dc51d04e6078a75cc621025a109a75bc1b7032a135437d87fd0f653ad638586eb8fa21baa36ac7650fea1b52759c62f0c6a1a6a047c163072a023a08dc6470909045608d801302293ac603a809e9d5f131c2734ead8c6618ec34d458585fe3ab22c0c58509d61602756c57501020dea755c2fb06ba0c7a088c11100423aa4069809e9d53038c07081ac878316cc1e0466d899a16cc1e2431b85f60c6a335c66b0d0219b274bc1db04ea3a5a38cc4cd07811b1636287188ebf1ec43af4ea78cfe16fc3fd8ea58ffa1f4a3c1c7f50ec91d5e17d83208d771aec3ab475985f63a9238dc7f50e351afe35f87828e631afc39846bd8d7a1d623b6c2fb063d1c861b4876d0e411f262c187650fea1f22389c7f70e253a9629583208233039408c476d8d861db2397c7130fee1c72388c7f50e211c7e39787e90e3d3a8e07381189d431ee4371c7d90dc53a7e093812b00553a76094812500552d66323815109091b2605680cc85db0b6c17646c78b361a8c26080ad0382135c3d987b90d921b1c3cd86e30fae11d4065838d0b7927564ea8b59054e0a6c4e54b5993aa2d6414c89ee93ab0a9414b82a313a93a6e2238445085e283274cc38f19993a5e07285e104893a560cc819f03053a4e0a6815106f9380e1c98e029d1f05c40bb81ac9b1b066c0d0818283c307440f04d879b0e36326facdf5049a09846c14df59bde093c6c44d8d9d1e36341278df49b0f099412682611b0d3a461e3890a9d1f094c1348d809d1301147444e8d80860462745c3e307ea35b266cce8b1d1a00bc0198cd89d1b3a2c63b803918d13a2e0188037007a31aa744c39b0641) (q (ReplayFast.packedGroup 6 0x407e2ba87189f43191c7d0501d843207fa80dc4f90a12181a80cc7910f6d40563249014a02f071c7a8501583da0b2a809c5230c0d404625a84e4a01f065c177500d81fa05a2805c79d0f693f4e0e484b71fa54026176816d200f1bdc3a25005815e032a801cfc3062540063c687b309b13c4604b8f109fff052c0a6802a9ffb05440c14ffb9a8206047fcc5df1ea93fde37186fe8ee71e743b94ff58fa616f27f9c14f1a291b1e0a486410d8d3fc6341868b0cd13fbe2c18fed8dba1f3a7f5c6ad1fd319243344fe78c321a6a7f2c3611fc716841db45e58bca1a6a7f0c5a104153f7e0e38d089fbb00ec04646518ca20b2a7edc647095619a27ecc6b90e0a078a7ebc0ad0b363b827eac14305a205b27e9c6b509c93f462b581fc9f9f14ac3b64fcd8f22104a7d5c6ad1f553f2e02c80cc9dd7070c7754f659eca16f27dbc59b1f6d3f26022831a9f6f1a947db4fc78d5a12d47cc4fc58de21b827e1c70f0ea93f0675084d89f7f19041b084749f7b3a7414a4fbb81660ee27dcc65309113ede7c987dd0b793ed63cd86f29f671bd437e4fb1829211d27d7c1ff05993eb629483189f57072425c84e49f53072425b84e49f4f05442434fa587e638aa7d1c1a101a93e861b784869f3f14647cecf7f1f373b4c2c14f99839a13927cbcf0f04153e560ad8653090d170619883be8b77170433985ba9f2706d47c8c6a505d93e3e35382ec9dd71a9c1768eeb09ad3e3600c82009f171a8c2cc8f899eca16fa7c3c077014d3c260b68f0909ad3e162cc832507711f763a387dc9ecb3d2426c4f4f878e11ca7a5c4d71e931eec3ed4f439dba033279fc7710dbd3cae2d0820c9e53033476e85be9e371afc3a84f0b870e364277ecf811d420332778c7c30f651c0636087b2801b00343804eef832a1f1a770c0cb0b7a3b7637387dc9da30d642144ecd866210a2764c0af01993b1e07885eb048d04460218110847f0b9c11f4eb7897e3ada75dc2f31d911b1e24786c68313182c0c44e43836e3c2a70ec2ff1e5534b60198edc900f371470e48058d3e3d0a047c037011d200e28a8ecc9003147476347fd8a2a3b423fccef11ddd1fde2608f648feb0e3472147ef87263d3a390c06f0e410c8617f83208fd30b8469647e3898e3cfa3ecc1d11e911ef61798f4a8f630bcc78d47a18ac63ca23a4c03d1d7508b617f8efc807f00fc77041d783ae08b20eec1d103b9082e170820a83e307540f841f583aa07d20f9c1d503e50db617b836c8d9306fc36444d7897e135a193c2f5064d0cb617a832c83d7074c0f541e983a607a20f3c1d303cd0836170820c86d30bdc1b441df83a2077a0f1c1d103c508ce0eb8232845f075c117431185e60c4218ac2f306290f3617c83cc86530bd4194432b85ea0caa197c2f5065d0f2617c83c887a30be41e843cb85f20f2a23ac4c108e90ede26283b68df71d2437d47478e921d1a394c7490e511b9e3a486e6832b1ef40ca46f78f7a1bda3bcc7bd0ef11cf63de87a08dcb1ef4372470f8e7a1c3a36ec73d0db91b4e39e86d2801b1ec400647ad8f621eb236dc7b10db51e163d887848faf1f643eb47778fb21dda392c7d90e491e2e3f7878a8f231fbc3c847638fde1d8a3cec7f90f391e263fc87888f871ff43e146c18ffa1b023cdc7fd0f351e363fe878c8ee31ff43b847378ffa1cda3e8c7d10fc51eae3e887aa8f331f443cc473b8fa21cea39ac7d10e691ea63f487a88ed31fa43b446d78fd21b5a3cbc7f70f2d1cce3fb87328f831fd43e046b98fea1ae23bec7f50ef919fe401867e8fff201c33f47fb8ffe19fa3e3c8050cfd1f16400867e8f871fec33f44f58f8613d23e0c7c109e91c0e3e384f48e031f1427a41958e02065237fc6ff03291bee38181948d831bec0ca400d8d82003235cc6b900193e0e023875685830b741604473898211ca208c4c30821103e261840e8827130c20943b9898a0ee21b3c2f706cd0dae17b836a86cb0bdc1b243cf85f20f3a26ac4bf09a9134625f84d089a712fc2694e8b87fa3a2a7bbc1d91eed3dc60e18f709ec70b947b1411b8992046a273c4c709cd3d461718f509eaf1a347ab4ebf85f63afa7a9c2e51ea5345e04d8d169eb70c047ad4f8183823cd27a6c5631e993c4e17f8f129e2b0bfc78a4ef585fe3bd2760c2f31d813dfe28c8eca9dcf0b747734f0385fe3c0a76fc2f51dbd2d662928eaa899b12cc5ac421585d208521e2c4cd078907ee0ec81fa83ff07640ff41fd83b207f2744c2ff1d110c7617d831c89031324240431985f60c621bfc2ff06fd0de617f837886ef0bfc1bb43bf899a0efa1dec4cd07790f0e26683c285230b9c148429585ce0a521ebc30107ad0b3617282cc858f0b9416342c585ca0b12100c1d9040109060ed8240848b076c12243df86020f7a1ecc30107b10d0e17e83428857132c2154429899610a2213c4cb084d0a3e173828e85270b9c149424983b60922121c1db0485091e0ed824684070764101434585fa0d121a0c2fd06810cf617e833c867f0bf419f437b85fe0dea1bec2ff06f90f7618083dc8847132c211442589961092177c2e305dd138e26384e289131324244448589921212241c4c90905121e26484869d270bfc74944e1898e138226fc4c709bd139626384e49a0307646804eb989963ae2771c1db1dc53b0e1738ec29efb011c3ac4f7b8f6e) (ReplayFast.packedGroup 6 0x2e9a863c68b0d06430630286649cc7188473147c980d2157c1c687c906d142e601c803318d930fe06f8255046630fc0f1507984ea410a804c1e303d63af638987069d6b177c633c4771eb5310e28f8c418082078a61fc72b0e0930ee0da9008985f174c2fc4c258b923bb260dceb50211302e06f85d9079d2fe65fc8c2e980f431c3e34bff870a157c2c14bf99822042c13b8bf897f7002c1194bf99852305c173825505022a525fac39f21712fae23b8bf907b92fa61c787bc97b3010c5e8c0e70225200627882308217042c60841e58e2207a2085d0a90452042c28f851d0a3230ec6128c431882092c13a8bff007a319c83c870d0dda07941f68661187d0796083813517b1042e85481e5186e01045f4810b17ea2fac06d83f104ce078c38686ed020e04d45e8410b821620025f2c0130042028a085d0a902160fc4628410b808242a4603827303c61c3437687531d822fec0af8ebd021604d45f24c098032028a603c04118ce099c0f1870d0dda1d4c084831502be2fee1c080a497f3004c01080a0900342a4603804117f609840f1870b0fa22fe460583ef0ba220025fccbfb04c20b9417385e104920904604802100260ba4171908d044e028c5fc85b7070215848604be983ca300c60b80c7186e0104854826703c61c3438586ed0da21f445f68c1b21ca2fa41f88be497d3305c02080c704ce078c38686d117da1d4c3768be90629319e06b8c6697d30e04133804121520b941738be517d2036c2f081090492057c0098021014d4396854840717ca036c2e881070bee0b9c17190d985420aa45a74c1b982e0104063826703c61c343688bd117db013409a805a84830ba417185c9044d079685482e505ce3a5c87282410b9e142412590fb17da30ec62190d905f2306c0ef87050e1a1c2c38486d10fa21f2c5ec803303ca0ba417182270b6e172487f8c4083cb305c0268711018e016c88081e5055217ca0f2cc1703a60b9417382e3155a2aec0f281ef0f81440660b82e905c6079c14e8a86a1ff15842be50fb85ce0b94120824b008243ec861d0c30fcd43f614f82a91359436617282e921b143ee17390e50b9e3a5c87d8c63100230ba87dc2e71d2e42a462883ef18c5017e026805ea1f317442fc50c58742431287bc5610ff90dae238836a98b7316c84a4ed39da615fa86ac57f21aa1f3a84ec2b3213943d62ef8ea49d57148c75550f381b6041a878c13d20e12dd65a582a116e943be31c855a98cf036c17282e7215209242f08c66a1db09a40f150eb85420aa455650e984fa439413c50e789ee14042c850e585ca0b9c871c0e50491438623b83d6a1bf013c02f50dd807a04d483750db801e006c08b5097809e04d402f4c2585ca0b9c62190971849436603a8202a1af019c04550d58e1e0782869c5750102080a868cea5219f004c3ab4c5b98b6058c60150cd8a3a09740f150cb9db2017a864ced903c1431e26280b3032943162b48ef4a1871c3c0f150c18afe1f3c38781dea00f401c0b550bf8a4a3e0a85ec06921771c3436d808ca17311dc77a50b780de158c1b550b580d20232859c52b1d7d42c638587d10be52c5658a82a1135d42be1d38756a15b0d74855c525063142a617282e7214f03c42f58248a14b01143ab4b59808e2d62851c7cb0af942860ee909f8dae022a18ec3a706394276001800503ea1c7c1194b95972a0a845ab509b8fa616fa846c2e505d2423255ccadb053a2ae284cc2e505d23f4284bc5e104854256033808ca1270acc848c561174d1b5e36b8708a11f05ec746508d80ea07ea845c52907460c62196c04f0659422601e81071d6b3ad40f1508785d20b8c1135085882a3d52594c41506b62c7e29b834293732c7c4dc829d1651420e0f185f721031f44385507f8ba617da83ec5df1eb541ee2cd85bca0b7110482d43d587aa10aa730c3c706c2124c73045e58bd2179283cc03d03b941de35a8f98a0eb166c2df4fe381663f8a81bc1c1015e40dc26c5073813607140c1507180661474134906f80be41b676c81e2a0d7056c3298484a0d302d405b802aa0cf1ac483150118d5a40423f1c1cf0fc541961b08e5aa0c707242715061839a3aba82fc6a720b940160e09004a0bb070426c505b8242182c20850578e1e1c0a774c51f06252f06075802a966b3a74015823705252c9e03a81d91dd1282e220844d178127de5938a1113ee10f45054b27964e2cd45e54e65961a2b8c22a89a49c4f415c504844313f128365068e2699bf05940b38cde941b11445064e63825a10aa713ce271752114c4fa4e27887210ec4fc4a0d889e10dc50640ef938e1fd471383931cc903ae07780eb035934a67318d29070e38fa82cc451088e2e9282bc44f088a27ca82ac99f093625fa829c2e5029e06b2828c14f0595413e14e8a10a03f07fc2d5901ea09b16cc06283c2a097092c1208d86a09301d4823c56b03fd3e3e0e18f8ea08b053c7a950438bc2181a820c145092a3d127fac7c31fe940fe75080caa07b3fdc0654701897e10ec090870109b140ee02681eaa07304941475037876e40d63bb87b8a06708ac773424181ca0902241c30105fe120a817c36f205d3f367e68774a0631bec3bd4f3f9e7e0332817c6810d0a121c0d08718a05b010c04f502b828a11ca814c1a1090d409e36e8754a04b363406a50238d1e19a2810c08103fd))) (q (q (ReplayFast.packedGroup 6 0x47ee34c86971d52044a8fcc043022547de11c82908847109c211812b06812abe565829d155d47d618082fd08452ae68758ab8a3e7076c18085eb0a2547c67e691cd133d20c641788310a25229645188a50a25227644d889d0a2547be0b980a6960347bc21e8431160147be57d8449160d47b62288afca3d746644c9899f020625fa7f2ce9f08513f36226844513491dce03c81fe8c1f3efc3b98fe4824702cc09183250c1e3f323c5c78b05520a944c9478b93320a9c54c440b8f16102a8f4c4b31f4d479e0428a1e968708d47614a75839e404251ccb4314ea28e25a1c0fb01fa2d0a53ac10114e946668f39199142d479e07d80fd1541479658682a1156944fe89f805c9f9b3f341dc51e3878e10425b3c2a9053a2d9a8b6c1bd239d0536010814d22d9477e22a812123bd478611a8f528903121c24081551d49467607e919ca3ab070c8ea51df864a182c20951dd8d4613628edc6a309a147662558486a3af06441dc506da0da016a8eac44f239d474e0208314a387470c66751d19d5204ba8e7c6a31ec9473622384531601418e0199062a39703b40d651c9950e0aa44c8415382b6054c1ee51c7825a0a520f2c1e50e0937961f78de4a38b114482e4ec580823b12851d0a30e11470e718834b1ca1442e298910aa383066421450c183323aba6f0cddf1bc20d2c64f4ec58d8646325b9c0391d8a435a4b8c68d0d0a43024b5c001062125464f88b7305522e824a4c95112d6251c14d894892d70a84153896a92a325c4555829912a146fe6d08aab164a0a844e24da19b420a9c14d89d29b432d9c14c8a129b2f365c67383871b4140061e39000a37b36946c8834f191946ee4f78b932373111c5c34f1f9e3e018a8dbc04d2329469e64691a71b2146d67528484a0b3015420d83429c4f416471351b38d1a1a1425a8662a363183408f8eeea35f1a7c0de845309b146b61c287b0a3571cbc0f451a98e2e1d7c76f51a78696366a8d2cae705522b2a8d1cb0105522b424cac29f132946861928412a33f03941224ef18c823bc28cec1431c85466e010809ea333040451251978db603728cac03500ba3c7c3d84d8f873e3c0a67bc7ed0fa933d667b838519e9338e6718d8f071a3382671c393070a338a67ec38719f9464e03a80a2a32307140be518f8212002c046518981b2452a864c033219130fe2ec8c3e8e0306f4380423f8a1e08fa75dc5171d75302e1f48c0aa29b12348a6513980ce44e286ec26721b9062621c81889c3b0ba470e517587f646225e5c53322e921260db88488b4b16945e5503f838240fa800c4392001451e01e9146a23f00ec88f5119807644625ffc51717fd416622990589fcb02cc7f24fbf82923efa402c4bf1009463628f918ca17304a414a4fa1808242e21eac61907a91fbe2578fa08f430bcc3f7474983aa1e82266c1d10e91132626484cca31b0104188439b808a0e6c7c3518b869e0ff418951898a360d3c189518788ee0df28c2c1c52049460e29985350d35460626b9035077145fe0a88484a2fb0724270517b84ce09ac64a51798a0a13f42ad43d38c960f4a8bbc055067d0f4e0a883d3096212128bac5650a42144a8b9c539068145c634c8691099604ac214916f80a606b26c2cd851a92095469c4d8584da095c6c2516d822e05fa8b5c1c5016e06b21e7c0d9079d4326864805aa2d31794123484989221352423c8471092144a8b3c1b5037e06ec4a14c0b870611c460584a722cb1ea43c05163888e126c6b85161a2c2458c59780fb13c9458e08180fd136d45864c38a330202292a74dc3c7092a35b25e5ce9b14223a6c21a8bcaa2bf15d404084bb09660df28aec5992219456e2d58512a05f12a41b7902f09ca065c0cd84870d1a1c6281fc0ad207e3e028acc0af0b320ee28abc1cf0d6e138a8aac0750401454e32482350592067c1475151838a026c792514f838e0bba8a6c42f0fee402c2694fd5836a3f52827c29f209d433e1ec84fb219d452e2e98230a0031a7c0de900120b5306e06d9088879f00f460d436b88e20f3c1b5514980020c4a8a3c26703c5425e0189096a28b0fcc2fb514381ca010c08b514180ea07fa611c24f04c2308a89fc6d30ec1440e1f48383220541be019804d20dd0c762948045063944f6022876ca27700840088112a273059c04651378ba217da89ac04d1a5944ce30687c2a26315ac1005027a04e0c427fbcff7019940c681883b6a25f0394123512d9e9216f2895c03903c1302e2388c0aa25317840728275048d1f1631687ed0f890cae0288531065542be0228529215d282e2298a0aa24f157c1c4847106c944961d38f7ca2470e8c890c5291f05447e1c38314a23b02042ba837ea2371784123511987220c5288bc0e5022d3f860598fe0a22b0e2c0b18a60a22706dc888cf3b09ad1d3622c87970e99443e3518f3b1f01443679c8742a0c743240314fa38d5a12e483147858ca6056c16543cd832e3e8a083c6ed0f0a041c22083cca21701440f4436b80d20e2c1b543cf89e60f3a884c53706813b1636d8ec4a1ff43fc1a0510784de078a882c6470901440e2388bb08fcb1bb43f285f8a20315ac2c850ff876a0da206ec069071a022a032c2f901ba019435c50fb9f3607821b4c0690abe0da2381c6490cc91b16362870286d30e341b450e5879a17dc206862508d13cbe2b081e11e5e) (ReplayFast.packedGroup 6 0x2e245c283611abd10265d2848b0d1a1a142c9866512e217fc2d78adb08122b645668ad50d3a2a1c55d8ad319862b3a42dc59310b628c45218a4f148e330c526440995b61a3434286650bda1a4490e898513320a845a98b4f16a20f1c20449859476261a3f8c0eb07b108a6154897e82db2e942458083242e1a3434285930cca25c42ff85af0fe209dc1148985148a2b240b687390e8a3e445e68ee716e126163508b63130a30ec0a28143055227625b1c98514530aa44cb49858d420b6c4c28a21144628a49198a26930b0aa44c24ab396c628b23f8c68d0d0a19942f6842d0b261a4490e87f12475284e5b38a128fe32ea43508ab31e721fc2559c6a1053e18b43058ab293070aa44c14ba9853e49725d2c0150046029a4fac223169127ce4f989f5174a10d45d4504f8d1a1a1490644238d2214e42119236979f29045e786a105d92776827925913b923868d2899a907320e4470516d9ada0fbc6ab4b8593da2e145294e658a3e46da713ce271cc9279628f8ec491eb27944f5483991ea0aa441c440981fa1022812d1db1e933d242dd4f0981ca044a2dccf090b721d0e0e290248b733c2410c82231a5a1a4492f8f091f8e088c3a1821f22da15648b185b9237227944f751b988a646e22dcc5791332164c5b386a30b721f6c3dd92631ec22e1c1508b4ea4c7295451dc2a1147549860ab926103b616ba8b1d163172545b62bc86850b261a4491786030c7a10b4931923f22da473c4f6516d8b2610b42bc916d15b1498e7e38ad6a4c308ec0ab49e5888a27928b1c9eb05422d52524c0fd22c5216e42d85af1491496e0d8900c8e871d0c0e28f09204b026c25d902494fb49845154a3d875203523a1c22314fa087c2bc85930d22496c51e8559179e1d0c3eb8a6f161d2f0e5e1843b141128f651e842d04461a14348922f16df180c31e4a3d843e29f45208f090432088c696868d0d0a1a4492f922f0c0628f43334a3f8d4a16e43ee8f90947b15e42c9848b04f209f40ed80f5179608ec51e86a71ee23d7c3dc87d70b7228fc5b1c2d1158d28fe4c6829d147d28f651e926116de1a94507cb63053a283a5b7c2ed0e8a1d0c37b87d71ed216e45b7526185a22b1251eca3d053a262a92dc6910432088c6968f0924b6497e14a905b1ea6495292ec2a913a5496e1548994a4af495c92cc2a913a1495e312904e940328045024f538126026474e41579ec6055c7a949db8d420aa44ed52558332494e0d280d4979f290491d921d15923e3c7c88bcea4772ae44d44f09844638a62b28b658a4216424cbc2d1132d276e3dd86f709aa276c7b4898a94fb088c10c8565039a3f1c2c8922b0c0a3eac792921704f929be35285bc94cf0bf417d835e948348fc0dd81b51315263e520829d131d29160dd81b5131d05b639e86f702da29bc5228a671f7e29f20b6cb6d02d92d263468685245e48ec33249dda09e2d924e3c9dd053a2d22470c8e1109d1fd60e08f0881df271c07787f5072a0e447144f09810a1274784525180a207aa927c33108553e9e2568fa6a49b124c9004955837606c44aa51cba39600aa925c0f107b949268d38269248f38cc729834b19a1491673982692379486e11a921b059147068e08eaea487065c272523d83320a524ebd23d1995260e4c3829f130527264eb829f139123d641c829f1069238647a829d11c1472e34c869701d2472a920c5070a1a16d2696c2fd1a59481e29c83449a5b0bfc90389e981760efa390c2b30e4126be4d789e713c6275c4f48cc385c248ca658c04f1a592e564e9829f13d92d9e5b38b94992300cc76d81dc941b32446618cd719621464506523f838606dc0de8986974742e459a49f5889a11045d149f393e627d421989f89c9b332c716834b1c992e3624a8b8ca47b04d46b1523b8a46456a91cc52522b548de29c833ca45713dc9154057803a00640078e9d00ad2e1607e8b84a46b35746b383851aa128361c28ec493ef28344fb423fa17208fa7f2d1f51fc948ce3059200a46327ac0d88a50a20739647168e67220639ba917c52122b548b634c868d0d2e1a148c1915b245713e42da4b6d828a050c5b652298a2e46525e0c6990d2e1a4402b842b06022f02903c505240d489e2b6837aa44b01cc03881aca3af182c19291d70825488e2b781fea44305bc0534a018872280290fc98b0206270a90ec2351ea6486e0cf8292a433003c00c80a6a42f010c053802102254856229844d1705484e08e82929de312fc7788848a04312440a28eb696230a8458841fd8ade07f2721c56f2041233e24e8e42907320e415088ce86a306e402c83508887111c221899a86a30c94090844b1f761dd437887630f2204fc1a883f1081d40d619284d9206a3eea908c01d0681423e072908ea41f1e1425e520d897219a2905c5030a1216d2900c4c51f7e19049005209959e2b341b08ad4a3e30a8c55551cd86020bf473188949437286c50b82d1152d286e16a82cf1435055e0ab81fe980f047c3068c069f9b3f344d491cd16193f367e691f115f9481e28585b4a40b050c1698f44a407118c830505b83b60a423c4c68d0d0a1992204c44d20b610243c4878ea4031e743fd51ff8d321a5c0b8810f20d206b28adc5330ab53dee2b285908b5f16bc8ad4e0f991a04d469a4e07893603f42698f7b027d33f67078cfd1c0d47f600b8025014d)) (q (ReplayFast.packedGroup 6 0x324e30d91f6990f16847dd4c83806a45d25e7c51922552f3635892029793191c8f443d58c42471a093c12707a92f162629030820f036c083498f931e47725e1c66104f9290e34f84d4941700e45214a0182f6485a2d2c5a514022f0c5e44a019416280256fc99f23da2b7a57dc99f15fa10ec57d4bc1885e111c4d04ba9873e3e1a5d2c93312720f1c493498393062b325c7cd1b1cb20e1c7164b83900e37141fe83e31add292e5c18a4b09222e025c4cd0107592e167ad84b317a11d3e25087a90e9d2dee1c18d1296ef125c24e8bc4948b2ddc5228d3a96ef0fbc2038d3696e307347924b638d4644b48ed4b538d463d2c2de4b51846a3d8a53eca7d15ad2d3e301846c969b100418a4b4987ce0fe47404b1d87fe0fdc1f28d6c95672acc56c4b0195a228941688ac295ab072c7a8400d80a20032569ced903b92afe621851f0082400a55ecc431f86463253fc27d1e1209e252acda9070a367a526ca4d18f231fc1f78c82949b293420383f119a9293665b83f3195d29161f88dae947710ac23349cf9b2634cc1f98d989253013486448438d4644422dcc5ab1dea27a2211c33d22e6108c51d847b22e102a62dc868d0d0a02a433446978b4a210a2dacb1d18e102de14f89ce815302a405b869714aa3f1c7e64335809a24a2054c0b70b721a5c19a82190446293405483970702031c299835913d216d42b78a4481530d7c05483ae949b02dc34b8a551f8e389c1118219066a16e405b869714aa48e41c080c7075e390c52240a98a72293405443358d2e0cd452ac6850d222dba19ac0c70b7202dc7e386970136024c04c8219044603440698d2d0d1a1a1419a8668941b1464494c0331db6078a1ddc3bb01510cd61c083a5073e0cd4916834723f609dc53f804b14aa3f345068929245204d46aa4a55868e3f346d98e3f19ae39946ec4335877e2d2419a8a7f14a924a655e85190a2e3652421c84312512af65068abd20c6365255ec7b1006a3c7a543ca871c7e391c1f28e38950f2a1c1f183fb1d052a1e74383ef1cf929fe0ed91ca94ab47ec13b4a3ba2e6108c00d83dc8d2f16e434686850d2e28ea2f9c5d10be5294e2f5924a949b0eec1d74a4380ce4282520c51903c528ee11182190b7202dc7e383810496031c348846d08ce0d1c2068d2d14824954299855106b60d7421583b3075e12ec257856d015247cc1da926103fa09dc5e8907d005a29345218a3b14a6291c6438ec51939294e6368ec518d528ee51d8a53148e36dc89a8d7c94a733ac89a8ce0949b29346498ca1196a31d428f8b72949b2934529804f227e0ca2529cde31b3a395428e8b72949b34446738d2f1a16013c28e9194948f15840338fef0115290610c8223016e3f1c2368d2d08ce024c06880d3013229049208e9f06b62f02521c5171e45290605b80d10b721a343428331077e0e7c3344a3b8a2e00d43d892290eaa013c026870f03c635e2518c04f009a3722514c2d111dd27ce5cb89f1089a2e820b6c16d1595276e58089f2935f2904526485b9572266205bc5b910b602da4c7c6a31e75216e342868d0d2f180c332440b8d4a44347c9416d943e0b4455e40b7844608646968223043205b40d0819b034a02ec0689241016e36340be810d23fd02de346816d0342086405a92230596088c10f85b910b602dc5668a1d0816127c24e8b8288172b6434686850b262b5c56d869f0cca17b47e6840a816f05b410c8223017648ac0d080b5016e263c42d868d2416489c2dc89af13b21a5c25e9207091243441af46978b721a5c4ecc68d0d0a19a234bc69102da06944d784290646087c42d8a41034202d405d868d0432488c16582230156164c24589d91f9a1a5c5148a3a93b327643528a2b2302288a4eccab31dd629fa4d7ca3110b705b40d0819b034a02d405d80d1131e1a3410c92230596088c915920b244e087c2dc868520c2117427291d90916276c56d885b159a122c90583d72456164c7808f8313b21a744d78ad1241203f46ae49f585422d3242dca530d3a216a4edc691052a265655c89951351263e10c82232459261678b8d289307290c5104971930a295247ac983131d1a5e10f822309161a445e78745148228ec7af8a2b134a2bf407e89da84532bd4229899c82db05b44fa85b90d1a1a14332866912e217fc11481c501aa071411182190d321a5c8598097012205ec0b981ad11ea490474f846706be015490348f58b5e10260ed827684531a3434285b90cca17b44b8866902da088c10c821f097a10241148a472376485447a4a4795b62b6434e8acd0916164c205ca4d143a291c56b8ad1133213547b280fd0f6e0e4c2054a4da47e48c2523ca1d15ae2b4455d919d133108a610c82230d1a1a142dc866512e219a40b684bd0812122c10f82291f9a28ea114c16d1f9a08a2421ca0b1085290e1688abe8453088c0b685b90432290c342868d0cd219944b884bd081208a2522cd1b1ce2379c6d2851916e508a61148a291c29290e0b68a31843e086411186850b721a34334848b0cca25c425e8409085a28c451dcac91ebe2c32518c68d0d0a19944b88669097a1024245842d08ce08a45188a291ebe495a518c691238d10262ff86990d1a1a5c342878503b215bc2d791830b6905b64fa82230432087c2dc8685039a418422e904f01aa1394255816d081127665bb8b7b171e) (ReplayFast.packedGroup 6 0x31fc6698403195d4a1631c90128907054424152838b4e0ef293cc2fd05fe02b40579278a4ff114c21d927f12561854490528185fa0c0408f812124f549fe216843b23ea2482336c0c50cd949f611a91faa057146c815527b91ae398c4905279922a19b4459414b829604340c04d978bce0f5a671cce31b2d49de6d582611c3549d62938590a4e7197c32c869aa4e338b473984071ac549be6b483f11cd929c6247849d093229c2936c1cd19ed49ae2b285670d351b0e28f86c293db09a41308e20931b28e44c68103138908a61148af093a7274c4f6829d05322cca934c5df07b92d5e2fe86010a251b0e02086c3062527b64e2829713d92c9614c8b168e071abc38149d3964a274c1518b569a5735641fb8d569a471b5c69183ef1a55499e0ff81fb0ae60b22932c0bb016a0dea931c6ad096a137a930ce59070e346a083c3e7020d2fee1598bfb03e9497e4b28f2712b9135e0db849109ad497625d83b2a3cf11dc529495fa3ce257a23ec57108fa0df292cc0810aea07fa92bc5e307b9492e28184fb0ab5490e2928756a483177c91fc47707b93f5e0d980851fad44661688f92a1270e947c1500b880244627f3d09304aa1c6c3828f7e8f3f132c7f347778bca09220c5c3610c8205247df900b0f3e062c3bb83b6884310841a251078a3a441a16fc2df023e1bea8acc48f06c2402a79fc1bf015e3cfc8ac500b89ae402c23a523b8c923cf27a4cf491f013e5e0c58f970fa5136622884d8a473166c919c6a324633cec6f1522f88f20f5a914d2291a4120fe5298e62907b20fc41e802aa45b48b48f889fca45b0a9415489ba9db7037c76d4f0b9e16367a914ce33072639e2913c56906f948562a2854f0a2547468e881ac9b670eb46d983b2a423141c27f855a932b294c83e827890b7265442d4d25872636a236bc3e307f63492044c03903c61b5c044520d9ce239641c68d1aa41338b473983ef1ccd481e5668af505522672901c50109f2156a8ffc1d9042947ee30b8292a35708dc1475197806e05840464ed38a323b4c5e75143a32e1c32861c29d134d41065588acd053e2bd24cac2eb1329253e0dd81bf129d048e2d081228b0715842c1400d83a60032815c3ef223e350e6a190f883e7147486190f883cb019c0f284eb09d246ac0f941e583c2079438284ef0e3607ca0f2c1e503c13ed6822814f1a12450c0c0478f892a40aa338c49520823ed43fb466f815a40f2239c6710cde0f1c20884730f3a1e3a2d8c2e90b621a6a8fbc5370679056635684ab09bd046e255811a82ab05640aa51ed8c7211b28f4c64b221a121a8eccec314a63ae28ebc357238d472e3ab8f0097231d1c1764a0f941e2e428e3c52b0631443617f8527221946ee2ee85df0bb6069c21346d58d0a1a0c36a415582aa00aa8dcc373095e16241d551a5810a30ea8cec3bd077e1a440d2842aa32b0684244518b8c8e1222814c3bd077e1a348144fb982b63ee2661c6ad0956490c661464b8c96193c28951818a3a0fac13790f8a2eb02ec1e15173808e1db278dc51b1e35456e8ad855b22e314dc1e15165802a009c08946198a6a1864289513f882a11dc8c3850907ad000e26284c10005444e07384af07b144463d584a2a21b15a428950d180763d2c3b283108b8b171434d406f898a1304037856306d942863569060a1071ab426f4f239eca3c8c81850758036044a1b3c70f179d000e3ad86bb0ed21d2c1b3800306213d2e26284c11e95413e0bd902ca063130425f84a0a033057c5e84f1b87de0c4c78d90098982130c2e883c8a007130426185d107d6400c8b283c8a007130425f83eb09411ef626084c307de17443de8f1b07913fbe35d83289f77130c25f813707ce1164795877d0f293e1e03880770e313d9626284c10abe0d927a5c06906cd3ce60b184a29e57130426180db07953ca61b38f238f061e9278fc3a701493bd602783289dbb17641e846b98e3601b40fa81470d713b6e2ec82309db31c4481d4413a3ba40642094ecd8a2a15f2762c5fd0c0216ba74fc2e70c2e1a6a743c6b50b4e13940cd83c29d07005401180a29cfb18742144e658a3a420a2f1c5e70bc61a6a4a6c1b1036625322eec5dd0bb61a6a72ac0b31e55391e290855a8c27184c30885129c871a943648edd20e938fe2b591549c7306fc05786a50b323ca236ac3311d9a06941e140dd81ba1b541b44d93844e03142d98d928a9b150c2a64de38d4641722a6c54d1e091fb6198904c8fcb1a7482e87b70f721fb43eb862d0cf616fa031c4c90a22009c75240618c2a10a2000c0630002018201fc51b007e174c3f24dd9808a3726292876c9b6f043c04e81849b6715a41bf4d9d8a761a6a6ccd1830ab51f56294876c887b10f43ea4d93878235f66808214867f014c19f4d798b36357a6b6c1bf05d91c8e2cd85bd0e4608326afc69d0b7d1f562cc869d0b7e1f543ed87910ef2475a699cd2907792b462ef83d695872b4455082cf158534be28392109a5b166451f4883910622140154cd799ae16fa694c34300a61c62688c2a3053a402218dc0470635152634e8f888a7b152429e8f049a1715042a58f0499ef1ac47574c1b8a3e0fc460d4ceb8d46444a673c53321dd293e24d848d149d335e67b862c99ab00c48c54bed80622fb20c4c48d03112f660bd8bd892ab06e44aa4cc38c8e4762650c5c3245d)))) (q (q (ReplayFast.packedGroup 6 0x182c306927a8cff250424684311e7519e632084c105ba47d441081891046183433c87c30f6646ba33cc5990b36207c945881289a3052432084c105ba47d421881c11bc61ecc268860b229a19e2268c4311bc61ecc26091f505fa0c0426889211cc6235c30686798f8616642cd8edb122913462188de30f66130424684d10cf218343e185990b36245c94588b48cf319fc88744d18862378c3df87b303820bf418084d10cfe1f0c304842b023a1bec05680af0cf119fe2cc859b0cf3247c945890089a310c46f187b30c1a1f0c2cc859b25420bf417f8301233a22c20c5c94105ba47d417e830122b2062c484890f12224afc486881d031212fc24686411f0244cc485418ba3ea0bf417f8301031624642688927127a24e40c4919d126513460c589192516250416e91f50cf2130432084d11262249445c8913104e19fc3fd8493015a1b8c3eb879d0b7a3ec41c680cb03722132268c64109824a2c4a082dd23ea10c417e82ff091e13443dd86c724fe1f1a363c60b0c1a240436388228cf310c449b88b7247220920c5c94108620bec33c929723b616640c58923126e22dc4128499038240dc81f8b5301063bda33cc941086219e40c58923126e24e4412849909a2070c81b87b916a61b8c948524d9eda22028edc93d12724ac445d5159a55624648ed924d22b216642d088baa2b325048ac51db898a250416e91f508620bf41808909121e244495f890d03121234320890b2266476a926d2ab123213144a082dd23ea0bf41809297249a24244878911257e24340c481c3091a190448588052267398c3d9913311a5493694b92ab1232250433c91599132062e8ac848f0315456616e91f51262493449246798cf2166449e8939038605248ac491992820b748fa8431122a246c48e8919097e06242468641123e134430687bb0f8e166c45892a1853e4a5a948c38d200947d628784fd0a1614144525077891a443a256d0770959419e6a883ef1ad140d61808d60a00f0fbc6904fa3875a009400b8fab1f8e027a745c0851a39398617f83011cc1355e4688059102d212634f884891570b7417088aa945302bc05688632516215249ac5a1206924c617e83010c161834950492f898613044974905815e02b4482484b85fe0c04425491f85fa0c0446a8e63122d208e17e83011045240617e83011152398c45a482b85fa0c04305860d2529113e5338431885a113c415842d0a1e13f42858505200e10c442389311202419c49a49018862219c285850509fa143c423882b00520bec00b83011242044c07e8e8b1aae0f846a9482b923e10c4415444f85fa0c04212819923ea1a0c17d8eaf06be113a41dca2910d5113e227842d2522240441d482ba00e24c425a882a926b24d42268920905720ac2168fa323f908ce2ec8232a00f133c28784fd0a1614148038921088e211a93fc5930779336e0559278927f0c94643492b8d4a16fa489c5990b36241648d928b117120ae218882a91f702bc05692bc8863241447d883b0862211247dc435087e23ea482c9050ab2336a482c43308822112480c90108a62412427c6831d5d20ae93f884f125610b4948882a909f10b4489927e905720ac4268445109d24ae422892b08a62492495c42d252224aa227c42d2522113c2288455127d113e2169291109a113c427527f9242143c27e850b0a0a211c226844b126a156447e4e11870e3842860c86b0976243a803d007124a10ec4225007885e10d44264edba51622ca66dc84f086a24aa49dd0071ad9247e48f842d25220bf4180842523ea213c0cc868312763abc49f493b888e49fa48fc91f08a61114422491f923e21342268924923f10b4489d1f50d060bf4180886fa1821092415c2fd085a0c0421281a505fe47d434883c5033e1a2c2448683252200a400b844d088e24ec48f893f1f4612d4830811310de244c41580fd010a0d8466d4d079a46341a396c61705211c7e1408edb0e5a1c4c928423381be0acc119871f1e994b0e1308c4287a3130c26083d09fb3074401c80691fb14b061778838a0af074428c855f20ae078a0f2c03903c94356019851921a9299e17d82fd1c9a299c44251ad8a2e46b295fc59b0b324af6457928b120d4aee767831296df1aa45b752518a62494295ccd7307e239fa95bc68b0cc94ad644680b310e504c628784fd0a16141417e8301023a04c42158846a567088444052b1891e183a957d2ad004a0bec25d809b1b654ab62579104a5570bf417f89e8a5530bfc180918a970710b45c152a78382032a952c59b16a54a0e17e82ff25054a8e2559104a01b07045a94fb38b223c02425c84b1f7220da477c1b3123623bc4268925098a02bc16e814325463ecc80652a385fa0c0408f8121254323747318930a53f242c16f929d9cc6234a411c8171cc6208a8d7d1af10153cee79d84d092834a7449f86a312814a7634e869f12794a6e73a8e2f25330e1472d5297842e220294ac8591cc6219a882c2ff06024412949c599239d31fe4328c7f10bd4a4630a91f4895b3f4c01282fb002e0bfc04f83ac890712b42414549889e1522947c46324c54a3630a845f23e94a2e2d982fd05fe03141e25289833e06640c0528783360852669c2fd05fe169c1e24cb39cf638f41f78e8498ff20b417d880d00b231fc63c8cb307e2320263cc3ed07d231e263fc2fb0602) (q (ReplayFast.packedGroup 6 0x142c28282fd06020894176c8471cc620d414f8839252e1abc960819703fe3452112c40d044a119c21883011ccd08961768029003e009400b830d044a20f2186c2fd06020c34356848f089e1174437448f85fa0c041868e6305da47d47e3848e889f0bf4180830d1cc60bb48fa844f096a123e15088d2889f0bb4227822511ed113e00b844f05da028401484fd05f645e425688e71212207424780590226134463c80fd1901113e112844e89a300a400b811318fd123e32486ad097241140e4814f0cce41e40c0444f9f56113a186c2251f560c34227c2ed10c22424014801f004a005c41e811301fa40d2186c2ed12123a4417680a105fe0c044738fb912190bb61768891014213f417d82ff0602389472b844f06160c341f88e5f1aba41e46fc8d9f187e3832227c2fb05fe0c0471283ef1cad0bb622792a305da0d8444c42ed85da4a0c446444f889e028418082ff1f7221f2227c2ed01424a0c227884106c2212a227d1f505da4a0c2478891089e13441b09001123d134621882fd0602236c731846714cd123e49b83611235113e15091f485db0bb41c084fd0a160bec17f8fb285db0e040128017014602841c080250a1647f443e901d1fe50876050887c83170bf418088eb1cc623320b5c68b0ccd04c64658599118102860b581310142441424592a30862143c27e850b0a0a087c44082d11ebe22720b5c0a10602132442941318142441424592a902820c0426492a305ba47d4218813110d6203434f81c109aa1efc514882d097e0bf4180870105be4a52098c02501424ab400b92a902824a8c16e91f5086200a400f813102d6243c40e869f036e3d8447d87bf107a12fc17e83010e024a7a0b5c0a1220a122c95481a125460ac48fa816b0d3e2504669818a82d70284954819702d63d44440418b904e0214477416b85a2028495481412546204428784fd0a1614143fa889c82630284882848b255206840a092a305ba47d42188925104249e434f8eb725022112050c89903161ab4012801705fa0bfc7d5822502621f8c2728f991102066c05083bf02d6087443288630926419210ec7e3092e08747458820843b22048fa850f09fa142c282867f0552211c730884082d747d4014801f004a005c154883c8263062c1128889091e226417f830102624a2c94b82eb02d6247433f8361174a395a0b5c1311122122c0c582251f56226401282fb002e0bfc10e80a11e02198442991f5252e1a840da82d1089e1d14176413190e6123c245818b1f562264098886d2506183c43141319122123c245818b1132052426082dd23ea3d0444086a1036a0b4426892830cfe1b1c48b8fbf0b4202cc3d192010df61be4304813102d51b1e35087f717221e8a33fc2fd0602398c41c44d191020b44350814905fa0bfc26889e90c1e2472268c881234a20a2247c48b031608947d5889923ea0bf417f869d091e19fc26885930b320ef448a467fa3ea0bf418086c689a3242432084c105ba009417d801705fa0bfc3e387c324021cf43e989151f624a2c4f488b301423bdc83d448fa3ea1a74245818b044a3eac44c864109820b7417e82ff0602123c430882b09a21f1c900873d10c61fdc8ce886689a30bf417f85930b320ef4431448f8b6e062c1128fab113247d427e850b05f60bfc247929723fa3ecc26846799a06401c68c44d18d3a122c11281490c82130416e8029003e009400b82fd05fe0c0495f88af09a21cf43fb890b1cc6467441e88d3120e06c460344d18d3a0bf418092bf0f8e182c306929d1215123e8fa869d0916062c1128fab1132052401282fb002e0bfc0da82d1091e02842688f010cc2113c3a28f90889f0b4432082fb0602113a268c1b5091600a400f8025002e2074268893a891f0b44245818b044a00a400f8025002e123c7c987450dee3da4268c0fd1079123e17e82ff13d2122c44c91f5091e020c7ea86f30f363efc3fb879c891f0b4424588990c820bec17f83011e0219847c98745089f1bdc39e8f690f1e03d41f98d4e844b0bec17f84b51f45062e44c867903160894959848f08623dc43d9879b09a23efc941844e89a347d417e8301121206244858e63053e234a247c48d091e2422227d1f5122a06243ce4225831647d4227858d0702052415882fb05fe0eac1d7848b218212ec04182250d4220ec61d422585fe0bec2c683ab09760ebc01280171102089404f444f9122163417d82ff089e12ec1d5444f891a47d40c4869f2506190426082dd05fa0c04227882b10c6219c7318859053e4a5c42a85a10f861ecc40281bd1059113e218844f1eda4a5a227c43123ea0624941844f249a06dc8fa869f0292190426082dd0cfe0894268467f886247d442487bf036e0524260867f1162240405782df106519fe8fa869f05ba10c417e8301015a408408e867f123e16847788609147519fe21888490f7e06dc34f814909820b7430682df1de2168442044d1903e204c41180b30b4246c4405418ba3ea0bf417f83011282062c2688927127a24e40c489331cc6237c33f829f252e22ec2d0919d123919fe17e8301031224cc73188df0c1a190425f848d05ba10c417f8ef10f8621b43d9880503824674957882889a3226426886798a1e13f42858505113913464a091f509a219e4955867f0b32166c48a88b103124a5c3cec29f123d19fe33f88908d8f) (ReplayFast.packedGroup 6 0x542ad82170eda404400a8023013e0d8c69781db03b2065c0cd91ff0b261a34166844f02da10c2227c1970a22009c01180ab09ba117c8da8db288632174481840b11e5103e43888870436103a0dfc1bf1a59103e10c83630a1a13fc2c88e8300460dec00a91ca86c703142d991fe86c31664537432584461642186c6470ccd0bfe0ed82fe861333a41408cf08603076c148828f0d06033a17fc277202e459217ec5ad04290bee00b853d1e8d0bc63458683201e0b22117c3250ee21e341dc867b2341089600b83cd012e3ffa0f5c1eb09e208ba0a3c5d3069614c428d803505e601340e982530502494438b87150e261d7c36887530e6213d419590df00ba0c448a5822f0b3a0d8c057813b0266051c5e2418b8ae64502098c6310c6e1a6a07acdc5100e2e0c95c40ab9c9a03d4055834919710036298800c81eb32b4055c34d069e388a050c3fb07ca38da028c3f707ea0f8471d402999f2385c0b18d4a804b146c189401f8936481200bc0170a1e13f428585051061005e02880170446228200bc051014203d45e68029003e009400b888300a2086402892ab111a014407a92ab0156028410f8881251a13140dd82db10fa21cc95a889502423e143bd87290e8e1bec1868fe081eb014407a821f11020a7443c40f5881e10c453382fd0602398c23240cf83320bba028c40f0156014494b829d06c24a5c0dd82db25160bf418080cf104604c40c5891f1cc603d2098d1cd11b1033e11292972516033c40c88e904360c9479f88f0819f089494b81bb05b64a2c06788d5102e03d605781310199033e94580a10a1e00a410d821d0e5a067c0cc8247019e0bf440f83251971033e09084c3252e06ec16d843105e2033c37086f1027e03d417d86c102924aa444c42fb81420bec1808cdb0c062932067d29703764a2c21880cd019e02bc041891d05fe04fc37887410f6e446482f8a29120a12e40c142ff810602bc94580f502fa28a407e891485e34a5c0dd928b08621bbc36f873f027e033406780f5015e020c48e911902fa28a2112d29703760b6c945843114ce0bf418088e511a2206c47c8e63098a02bc47e844f05e101462188a6701560bf418088ab044a398c1b0805111ca206c45688fd089e06e405684c305e304847fb405186c20bf418082251cc609fc01280ab0a16080c2188a6701420bc417d82ff0c721cb41848c97195e32a46558c9d191232dc0e980510a6207ac2e885630a3a1b12184c50f015600a4123824b05fa0c2465e8c951936134492843098a1e02ac01482470496028431282fd0602146c25683090bee13c42e88c991976323c02881eb09a33af462143098a3610c453382fd06020fbc1848465193232ec6478f4100a214c46888880895b1f7c3f387110e1e310464292511915123e399870689071a34333444f8292050c47f885f090611921b0c025003e005c014881100b2220a186c2b91f210bb62e883ef1cc908964088873037202ac112888110f2047c014850f04920bb402c888485db028435988ab229e21f4056885302860bb45ea8ff685db02b41408bd71fed089605588ab053a23346ab881711520bb436481318376028421886df0dc61ee482f88dd251a236426181210d8205240a188db09062162055c2ff06023ee4112829d0262236c055881706c222a418688dd0d4e103c6ab88d1238a3a84364440f8ab20282186c131044a0a7418082ff1f72236c055836105d60c342ab8226861b089414e813101424a3446c80ab061a0c0417f8fb911b60bec17e88d111ae0f1c64c8cbb195e01442988309060e34446474361a51623541b0821b11bd0d8640b859906c2237483b88d686c3205c050928d11b20c3479f83250ab22342186c0a10862355c2318a668157089414e813106020bfc7dc88db056202ac10c88a9061a088c46f430da55623540dd80a108620c3446e928d179a23644688121064a3e143ba8791091e103a186d1dd0f663c3c3b88e551fc2321c7f192510e5e3d32098c225054604c418688152556205410c88c105fa0c0473188c50376028421888a706c2232435389350cfd0d8640a80a10ab222f417e83011cc62314460832505fe3ee44638fc7117e0d847244131814202ac11282a3095a134422783b505fa0c0473188c50436232c09886a50d8e1f6c2df46c781421de47c2867f8ab222f2268c4ad0142185c05582250546487405088a709a21a942aa88ca89a3028418082ff1f720bf4731892f118a048426888c7086219fc0a288570d8e3f8439387bb20ba23240e484b91f691b1e0f68ff28cff16840dd82db0dfe1c9480a820a89a3067c10e44ad844a0a8c18688c1014212b40d2821c895b0bfc17e83be861b113c05040ab844a0a8c14e80a101564a2c18680af11aa113c460430d844a0a7415180ab061a086440b448f878e235a186c0a1061a113e11a872c861b089414e82a30156086440a40ab85fe028417e82ed0c2e02ac90e88a7102a02cc4f488c0815702ac05080250a160bf417f80ad015e229c458927d046a067c1e2868d1f5d0bb617e82ff115202b4059881713d2235210ec617052902868fa80a1043a0aa4112c8810d5e4a5c32480250a160bbc0cb81ff0595028642282ed044a02841e3884a85db0c348fa850f09fa0094285850505fa0c04176430d814220da112c0a1106e47d428784fd004a))) (q (q (ReplayFast.packedGroup 6 0x339a06ec51101b90ae629d84208513179c917423f8072441a104c51b2015081e35982ee83df070c4a7416d824a46aa060c017040a047406041498a72108a0a0c1b11c0d046e2dc917481eb0bac47a40dd8c3608fa043c49f16ed018e1ff8b48804f009c0b6808700c63eac44d8887044221fc07a8eea80c7009c031880f04120a240a481ef038205b40ed81d91bba37bc1608dbe80c7088c013c20902da021c08e82e10a2213fc28685070282081c013806310fe227c43b859b0d4a046c44d84bf1f1e1cfc39b82b920e6054444b864120661f0c43a860d01b90ae644f816d040e21fc08d889b1f1e1d143dd81c3110e3cd407ac499111d018e04384b90916081c0b6887f1dd6226a013c08702da14440ed802709fe3b0c15a82b900c60f7c15e84b902f63afc204860708ce1a5c6a680f51be2362c12d88c2857b143427f8141010e0ae404d859103b63fc4148406380c6021a15cc0870282071415c84b31ff90ae604381db057212ec74a828e8573076c76183b7056a05040438207038a08240b6811d05c213fc286859110fe227c44988a3112e221c2cd86a50c16190415e87c309721cfc7c7889a840f087c0a0416d82da021c3a1850d09fe0b342db859103b607647b1887b02da031c043811d05c23eac44d84bf0d460b3c15c82b31b7a37fc6c182070a32328c02690c9226a06f438084d911261efc76182df10ed0b3e0ed81d91bb635fc12a88750a1a13fc16685b70b2237ac28c8db9010e3eac44d811d0b3605b406385110a0e327c02690c9226a06f42a480dd81ba2292166c89f044605b215ec381030a060c74980ef1efa19aa145c0bb0e3105b6104816d059e21d441780dd0552228a144c6ab010e163477c889682db05b443f41ef810e3f4c44d416d8442050604390170959046e7d5808681bb076c3018278810f214408d880f0282046c0b681db03b23d8c43f840f036a076c0ec8f6310f6050c7e38887023a13fc28682230b22227c11586a51f22225c3a28641092e1cf423a8c3b1f7e021c06e8fb68283087c407811b82da3d040ed81d91ec621ec08d887f03de0514260811d036602b417082890d8206540a0873f0e4e1ce443b8d6d1dce19cc14087e88513076c14588771d860a22145c11f105d08260ed81d91ec621ea08dc11b041207bc063816d03b6008c00a809f10ee225c115858d110e0214184411b90fe07bc0d9816d03b63b0c08d82890282130c449428991260484417411b83b607647b18511004e046a0a0c11d015a0b840ed86c10e7e35b4350872d1145046e0a08143023623b2115c6ad1fb5082608e80c7089d07be0f7820905a221fa104c1db03b23d8c0f7840f11c507be7a0816d83de076c0ec8f6302da103c17f887e83df226c25f8851036e076c0ec8f6310f6050c218811d05c207bc6bb8d810412081c144889f0d460a2c43b830104550a260ed81d91ec621ec6c082bd023a35dc1038209051221dc16684bf023a0b840ed86a71f1e1d1439f819505b61f0a144c11d040e082425f82e109a107be44d8851036e076c0ec8f6310f6050c21881ef1b7e12fc08e82e10a2213fc2868507040e0a2443b821f10fe3e3c3a284b703290a2608e8207043e08ae0ed8ec3112612fc08e82e10a2213fc286850710fe3e3c3a28195024220c20f7c89b10a206dc0ed81d91ec621ec0a18431023a07bc0118015101e027c11585b705120b046788085110e16347698df285830474104880f015a12fc17082bd058221dc268c28b0d4e0b36110887e858312fc08e82e103b63b0c449822110fe1a9c7c782b50e7e0b3445142898b6e0054011809f101e21446748085110e16347698dc08457047440780ad113612fc0db81db03b23d8c43d814303de081444f82270d460c043fa887705120b043918dbb0a3208ac7ce42c1860221dc35786a3023a166c05684bf03b607647b1887b05c2144427f850d0a0e0a2c16084b7823e20c2160c6a3097e1b040ca87b30fa61ce47c085bd0582122c2bc863f0cd10a2608e80ad05c2076c6748cf1051240f2218c431023a087c110880f10a2226c44f8f370b361a8c3938f0f0f761f4c7c084d70b7a122c44b85790963191c79e443183b607647b1843110fd12b608e844f840a089a218c40f1bb90ede26184c112590d8e0e484b706c31ac427242db8c12484a166c60b0f850ade2ec909d187d0ad60ed872c82db21d443d82d310a10476438811d0432203a08ec11d10e2085c43f411d889e21c4256811d06c61a9c7c7915d11150476438816d015e04720b6c36311150476438844f059a12b42cc82cf0d4e0b6c0e084bf03b60764404816d1b72376c6bf82b5056e04740ca903d1dde2f143ed80390a5e175482b8360823b076c08e8289051e21da0b6c2cd059e21c422784ad10ea0bac21885990d4e05b41b181db004614340ec82b31b7a13443a48df9076e40dc1bf877b0dce137470e84b1200a08540418d8c89bb1a146a086031f99134638e871322163c1a256c21b113d0b3643882cd10f5113e0b6889a85170af4144828b1ddd09466c182511a6905b6438821902d910c6166887f081f2144168887a82db1ab40b642cd83b6076416282c703421a348ff416d881e21c40b682cd06ba498a166c16d1f520d8c28880270046005404f84b51b66139426f819708ba046e752811a82db3ea410d84ff0a0e) (ReplayFast.packedGroup 6 0x1774809488b846a055a444c883087e2c0a443c10d021e00aa442c1c501360352441c4d7086e11444d048819c3233e41c98e04908b1a2c4224815808a0e94408473d994a38541a68e0a89af266c571843b15c1121e28588348673043c40a4337866e0ce4243410987da0422112c4d70e7906060138225030121f6048809705ce0bfc01581ad01da0a4a0bfc3cd02fd21ee350811290f3192c5db8bb3092a2992325ca710c9521de23a925490eb3c2c6724873806641b2438c6a123f121be1348abe90db11fc25e486b813200aa433c2691419003617a800c90cb15cc34d4863955626ec2298b3e90c333d41c68e0290bf14d4311485d9d8626d242cc85913f2273414f89de8bd317a413c485996ea0a741548b5a90af0d741d645498a9209ae13582691ad11f5602387d490ab38cc7d28d508faf114c5a0429b8fae0a6c1538b2485370a6c4d9437f86fe0eaa2a6c0430a99214e09a8c1a909b04d46b3484b8d221a1431e48498c42113a423c5371cf921162bb84dc908339c4667834f1c6120f6345883c89b3024426c429b853626b241ec5770c3520ee2c785890c35207e00c881e9073178c752483794722634503483583520d0a0bfc1c502fd20ce30d869a90631aa4391482d88061d7a415c75f080e375a364cb310d9227aa3cfc79f0c3a0b7a414c9c305422c8a413c1bd129520961fe83ff07f2391230dc61f0c360b7a243c4f502aa121a2b8c5710d35208e311869a904315ac16f481f804204ba40ecd951a72100c6d8481b8e8602a43fd4819962e0a744d948178c860b7a40ac10d0841204e2c28f00902301cc8f744198832462c25e47fd8ffa3812407c603101b1aa4332480b834220260cd8180900f05e40b981ac8a9309ac69a437f80ea15d4680854906fd201634682bd0ccd1ff670b83831c191fee25b83088fef196c2ee47f5a416108a3f8c5e505bd1fa639280a28fcf034c06881ac86d713d41b547d795562c444d54037806e1c32242c15509091f4e0548308806f00dc37686db231d09ae133826b1b551f3e85d81dc8f8f2d9c5ca8a128f872df414e8b5e8f7f087414a85350ab51eee01c9143179d1ba634a86890c790dae2b8837e8213036c0b1803706d61ba408444c780d2131a3d1c267049e351a38ec71d24311e7621080d48f1f1e14529464f843e25621e2c22f21350dd61ba864f232a0f12067c235019d1e3628f91d28183030410a477b83423c4c74985ab07851de61ea83da8eef146c7bc477584be46223b0c16f03591d7e3af87611ade10046a9476187d20fac6ac475fa2da35d23a3c6490ccd1d1603e81ac86f70dec1bc857109090b2628c81de835306a4164450b8352142a2e2c1a90b890bee0d482fa826306a40984743835249aa3a0c1a924ad1cfe0d492728e7b06a48e8473983523ab239bc1a90eed16c60d485b08e6706a43f84731835245a2397c1a91b311c960d492248bc706a42f145dd83521772391c1a91d3d1c760d4916a8e2f06a48c1471583523d1a2f2c1a90bc91c4e0d49052881306a420440eb835203aa184c1a906111c060d48eb28d4306a475441118352044234dc1a90d3506b60d481ac8d2f12dc31e46938782407a343c1a905920d02045c00b000a022a265c1610111131e7bf8039213d10be29887c083532f8c26381a90d0e1a4c2178f58898f1a4c34381a90c7a131c26586a0835306a434b8c58835310b409e84c709961a4c2d28b6f03511bfe1d28fc88df7151c16f442f8c7a131c265855908c906a60d484c7099626fc4e1842f13811be628186068def15642d246f387262792377c3e3069e1b0a02fc03300bd1b660108200835306a437986f703531a4c0d482950dde1b6237bc26904c230ca379cc1504ca303a377ce97184630341268c0e86d71e0c3be836a8dcf00cc0f946d98db2099c1308bfc8db32fdc1318c0e868b14dc1a246c985322d5215bc2b3056d1b1e1b387608d8b147412e8c2e8d6f09bc0ef870b0e121f443e585f909e63cca01fc25f007d1a9e621851f1f86474a350c5a518b11a5e31c8f588d03004401081168cff18e42334673a45a2de44f082a71655192e5778a63091a297a320c50909f6164231fc00f1811172e17284c70d5a192428542f189563e62067c2f124360a4c34080ce8b8b172c2e246378b12163c25b461981ca09d408b46138e0a2902306c6e5019517de30a863c8a1f047c090850e8bab1adc7d445bd95f62f044d2843516050b2602a916e82b7056c329906b07b60b222dcc1c70d5e054426484b31ff516be0e08efc8b47405c113459d8082432c62145638c8e19922a6c073244115268358d8f1f7114f613081de8a5f024c06a4513837201647a18d5e8a1f46a4928450b8a72367200bc01716ad141600b921489fb005c8f444f5802e192a26ec0170c31055600b815489b3005c78844d7802e3ffa268c0171a1512e600b854c896f005c30944ad802e3ef224bc0171d8911d600b8f5280af005c02b444f802e2e8a218c0170b5d108e00b8bca8843005c834440f802e2cd2204c017164d0f7e00b8bac876f005c2d14309802e3cb20c3c017030d0c0600b8f0485ff005c74e402b802e00aa16fc0170a25023e04786d90dba1f443e785f909e61ff216dc4851b6505062238140803f06dc00f40a187ee0282167c59b12550b361c390d08583132c8dd42bd8a46)) (q (ReplayFast.packedGroup 6 0x27924c4c5350e7d22e643a86c31c090be685881e285e70bcc17c8e2a90f326fc3c2c2a9165d10ce219844d1381179e7378e73080238b2163c3010ccd0b163238d968143178c7aa405181420144162840113110b1602888b91c81021e325808710f1054e3c28a5302a5028665980a11c8a0f8c7404153858e0b142f38152892721e4249849f14f526ce0de92928cdf0b8433749ad85620b5a4d0c68b0d221a543cf498987d638d23c7c78f214d1b6655589bd05522cb227ac1750fd10b0e2b982c30db21cda244c4f50911257e0d081ab090d254618086648e8b377c6f28dec80f301e43a249158026466a46bc55f1f3d20d64af8adc8aff293409a88d686870a845a3415d868620d400c815c81471724051444999a20fbc66440a38aaa028a1d5c44b089227f2051c3ab014608842ab885b07aa276c23488ae8757028c1c0898881470884051855707562454339904112a20f54234857e92472b341548af48aff092c2a586b5004e16dc75791bd108206647d0851914820a54384861b0f9615742bf4915814615042a5855704421ad401385c710b60f54234885b07aa3abc0cc82950c36238449180aa8757155c11080a30d6a088c1d59041014a0f540e484691d5d0eae05189150a82152c35a8027096a0eac03b836b0cd1266e4cf90d916c20a745c3498d9f5602924c4c223014a3eac05149158a96155c04186b51fa624545fc85a7004e12d41d584df06e211a4268879e92e3134476b489f9372227c4ef82991695030e38c88ef01860d0a4aec97f053a28624a7cacd053a2ac24a0c9411349250e92c83ac92832b5c14e8ab4927b2abc4cd492b9c0a38341c28e188147155405145e98bd22492432d08d10ca455207ac0f512e1028e2ab892b004e16dc2e480a30442152c2a0885b07aa11ac45788e1015646f44208343001e0064265855d12733b4c86a8c728147171c2ab82230442152c2a0893907aa028c49dc46b0156238249cc22110b5028e1ea8027121a0d0c7c3800f0146248c265493792ba25a4498c2a912890a964988937054a27aa49bc2a705462e4a49aca1d010a2572499cd150f0a01fa498caab16620aa44e142a5854a2842497d1a3133d06de0e081b7128524b61ea885a925715542ab8e269143211c16f84dd11411d063ab80130e81249e2f183d6924b09e4871827c92470d0c8fb805306e21c62490cd2923ed247e25e8839231524767388d1b072a39ba48dcaab088a11344e14919a1460782247c2af091e078a48bc3a9014924562d382231f0e40b20fcc1f90429244e2d9866d018a35f2488c71705bd243e30d8294921b0f5419e91770a760a52485d1011ef6085215cc29105720a3a484c5b3018a0852483c04301c2043404a802a920b3d440cb8d149207003c83a49018c360a4247fc56f0ae61c0247ec779214d03868fc913b01c603843f3902c8bf7011c6e44049862e026402445f58bf613b42fa411181a2044247dc5270c82181a47cc211244523de2cd849c886f10dc22889c091eb166c8e740b981721dca165c0ed059523ce4f68d8b04ca36d2074c0e9048d23c60e5820691df10c41de48dfa09a36ca469ca45139d22a645488df11a523b61f283ff1a6d23ae7178abd1b4d021e0438a72888323ac47684330882267a476c9ef086a2e1a475cb8b13ce11345bf48e987fe39b2473cdad1a720fcc6da45438a42150c3fd42339cd237a472d82331bf9239608181011311238e1f28d0491bf0e445bd489b8d621bfc272483d85ce03a481c482d8d2220f2415c83f08cd03a6074889a86e70dcc0ae475f90561d7c202882c91bb461c284923e91b715b41be48d99b22349467248d7a0ce3582466c8cd1b4922ee45d918c8ae3482c2ee456d8ada15c2047c405011d0f6623b83d891ab397c1c38d2091a7340c1c58e2491a3009c18448cd93ca38b2465c6a90ccd20ce17388329193385c68e81611ac9231e69381611ae123166e18ced070e372a461c0a90e7d230634e8fd6917f119c76191e71cc5080e0a78202917b180c33548bb9d9e0caa45cc3e91cfd22667168abd1b491fd621883c28dcf149c32d87430b21132e30d88a684db09b426545a184d21b9a1a8c5a106a114be2e187f4816b02d4297403f880e00fa326c64d11310dd62d583748e8f1abc3a342f18d5a0bc245bc0411dd10ae602a82b8916b11dc1cb84f906fa008427d83dc9167162c2c388b1804e0b7a35cc1b312750bde17b8fd883ab075435c449d893a33aa338c2d30ce1103e82d840e85b70e741b582da90270e0440948af9e2e39c2412c8af104a34aa457ce3d1c8210146aa48ad8d4e38b2455c29320b60bfa454ce5b1a3a0e1c717482d87da20b471d48a7a0b612b2452c2a7170d228e15282a3141122862f184268d9327748b142978d9222844e1829713a1228614e82a31645227e4dc82970546273244ec0170c79226e07681ac913308ec1634897804e108212dcd851a9a362c12d8df0898f0e342634895912a31bc1c28c74912b0e4c1c38cc6840701f4101482b9bae20ac7b3875e81d703ac3a0487f905e228c154887e8f171e2c4d491f115b5224e4d28b0d05522b5a448cccd026a3592447c8831d291e7e3cf869a91131aac334407f80fe0de2441c091012e00aa26cc12b09b1135e26b88831112269219cc027067209f2221cadf088626942258ae2911b) (ReplayFast.packedGroup 6 0x2dc4f1471d802e12dc2d8407b80f61fd231fc71d0c7d1ade44c87c28b2f412c2a441f98b0a24ca05ec0bd03f1084e2b782128b2b076441043c58b320f1227ec1c510f910660cf841887a71a444224181838a0602177c68510090b6e28a86b6856f095415b42c38a4e13f2152c5950b2e1f020dfc8f9058503060ef82db062e06fc53f901705b614a446081df037e120c1d38185021a3a5418b8027044e03042b5890f10b506fe0ef82db07320c5c1d388c1037e0a9479388c905de23cc08a83d28bcf1d1c7e843d38052285a177c4831b1a1c6417742a583be0b6c1cc8317118206fc11383c10af20bbc93188c5119226bc15242ef8af245f446482ee85b723041e9827d04f203943e781bf07a609f40ef8027044e0ba416d80e1120e05d40b781a906bd0b6e0ef81bf11820f4c16d917d0bcd0b6e1d68569044e09f413c8027227614842a387d7090647cc11d91311b2608540d082da8bcf23040ef83ad0ad209e401385e70bd61f5a2f3c8c103be06fc1c080511f9a179a3ebc5210df5179e12588ac87a706fc46081df07020d1c1e98f27202e04542a487d7103a22b21e9c1bf1182077c1e992630bce1f5c46480430a91179e4798aab0bce21e21e9c227037e23040ef9263070223343eb85a5119215246c387ed07aa004408a8db307a6467a466c5e711e622b2412c7d10be9207640e8abd104923263eb8549222e361a462c5490232361a460c1df096a06fc0ef83a307020d1c7e688cc85df23cc4d941bf83be0bbc35684b50cce05ac8088199037e0a5445cc6431189226615489f49033206458c48639a062af467247f19c662af46d542ef804e077c0df8471042e09f413c80e505c616242c786af0f9e0e7423382ef0fe11f3e7a881990d5e0b8c3a3848302d60a5439b46d980721f3a238c92d08cd0cce7028abd1b1106fe2388f4106ba11c422e81df0af2009c25a90110b1e120c35689fd1f56066c0ce8667124e045432483010ebe2b0c36c83a1066606fa36cc3ad1a0212b610a822688e311c425681148d8b0a540d28214895b405c0ef86c508e2025402184bb02d6009c25689b48d8b077c25d90171d2a05ac2e0c29513690b2e12282cb048511c601381df08e217042c786af0cce151c1804029805223222e0c54908e2077c1ce846705de10b42bc89b285df1704198819b077a1a1417744719236119a152caab054a11c494986d883bf218c3628f51032e085c01390e713021abc80b81df1e4e0b8c320827901ca44ec82389050a42108c776892506020f5448f86668d8b1b140ef86ad1d5e066c46046c59302448444c81df068e1b1244cc8d5014a077c4c08863049619041a391231f9a22e4716889918ce498246ac1df13020d1c7d5912111aa1b167e685e70d89235646a8a0891733f3445c4a0990c619044928ff313cf148488048d593021904431810f170a44847d581df068e3ae42d288b9a4121b120efca091e82282432086ad10c6077c45c8667118b192449248b98c82282422e90e703be188c431802721d2108c39f41df941227f44c08fab2276489c3208f5b2242218c125834704fe09e411a835b014a235445c89e7130623140ef4a099302218c8738641004e282450682e30d5e3d4413c819701ca14842118eed22020c044828667124a0f5448f4a0d941202944c0912110c63bb450688a9240d2836290910121ce009c180864113a2119c1ea89249413218c4c084670c821484776835b22022f247f98f5b1cc624924e2c08512c52306460822682af15ac0ab8fd093572f940528ff304910b0e161869a930309f44314947827204f463e486390c627bc08a48c18a42242a431ca091e82152450489ef0af2085c7a888c110c606bc55488f5150106de0de81b681db091412180ed1a29218e55588c10d3e218c4a38453130227147eb89aa941315244fc4a0794362a624fec6ad09560c32109c2130ee527e64f68aaa93df405c3c549ed93260aa454c491b87aa26d2336c3310cd91f5e48d87d7137d26ce4c98aa9154e26cc54f49e78a3614746c841df90ea370c0ef87050e2227869288e22918b21d40ef86c3118a1c141f7871124a2392a4efc3ef21f1277693b826504d2362245cc8b91b12279470248b982ee22e23f8c5470a5e1fc2238cb33055227120dfce171c36383470983eb08e206fa4d8c5990b3626c2476c8ed1b5e0f9c69d433386660ef24e8d051241d27064e0840507d63582014c1650051273e69a8da307e636aa4e6c9c11cd20fcc6b249c19ad239b41f68e76937b35c474283f31cf512267378e7307d6399a0bbc1771c0a0fbc709443388662aaa0aac155091122b64568da48d8b1b146d249b9a162077a4d0c19b1d5d25be3568f98822f045c0c248df86b6237a4a3caab12de114c4a34833884620ca0b2c16502ce3372404c6550cb61cba12cc3c30ef6202212bc2591c4235cc12b8e008faf1f5c555425984b209c412f8df084b3352412c8d4c844b043c11248c195562c4c51b8b45167e23044b7417782ee382208bc11701c6060a4bec8c30cbe2682325c1711205124e2b88606810f192c249808692bf10541ed47338342066c0be41bf977625f45c081bf178d1b163618e2c890f070494944838d0a120a23dd0810d8905ae341816a85130a244af848708f61cca0bbce1119fd05c60bb8171035923567198dab11aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9416b43bf8a4e0d444044213877a084c1df4225844a21ea223c03921ad10462b48410878b2aac1e28aa6803f111c7b9801e938b431c30d49b785be0f7c05e481f903e01e24d0c5d1228925fe30184b892e705ec07048c78a3200e413088c70e12078a4aec27d12a709e4021817b1e1124fe1cc8fac902f159c40b4777880e1dda429c26710a5249e29190ee9233058400647938a3a00cc87641f384e607ca208c52907321642032c793032a0194208491187320c62463c7cb0b05229611189b69147148c36a41878d3604c480d8186913701a45ff8fed1fb921c621691d90b491e164cf8785114622923c2c7851555214601386a90a8a153c4a847df92e6338a3b8c0cb254e20823b1c59b131d1bc62fe850484b3096478146e18d064ada25cc02709711b5632e86570bba2442360c5191231193e19886628b770f7c11341fb840207ec280856f05d20c2226cc02709b23a522d4c6910d32120c37389d88aff00e485e912a85f3147413482f88ae742547f685828a271f7c87c43c5878a2aa4312878b1326085c54084532472193a1e2c22113d90ee64e28aea837706ec68343559556264c5548a9b150208bc4ac4353830a231c00643518d56148c32a85870b861fdc48840ff939a03fa105c1451e9d01860bd8870801b25fc0068851041608841a8895300c228ac5128447145a085c91c8a1486a3087c006885104172874509820b145d0cc632186450a0901867a08060857f0afc79b406180c22872183c19b2021018603082a9145e180c1518a1680c328340308953001a214410f8a1d04172574066c2e70c2e153c2a2830880c31564512820b142a01845138a1f06a2288c02c80ad03721ac421a8121019a1b843788763027e0d54512800d060a101c1f88a21205e318c4938e6c845f02b42cd85128417085c50e82e9001a214415482a312ba28bc50b86170d62324c34d86c50ae61412030c061145e117c7938a1d07aa257207fc45d06621b544d083c280c30f541508a18801b27d450f800d145e018451682230b4e254c511897f00b206e476486e10f220a848ef8a1907aa289a030c97f00c2254c0068a2f0b2627d450f8d5f0fb61b9402c81b90a263b2405689ea80c300345178a0912fd003603089e3145627d434c897f0772117c15e8a25001a073407f8a2316e2226c0708549142e09ec1ed857e81ff00344bf89e314560ee422f8a27024210b40308a2d13ea287c428854f043e2874352895d078a0a8c0598a17142a324c1ef400d92fe278c51583b908be289c090842d13ea287c4a980590372003451180f7815e3b2411786de801b25fc4a981b913ea287c02c89e314560ee422f8a270242130c512842d00c228b42c988510b6616ac50a82e1015a033437086df0dca1bc43b18f0f0d821f6c09f835506a60834105806d0b76141407b80ff060e15842e7800c877325fc0308a2d13c628ac4fa8a1f0772254c02c87710b66285472185a88ee3254c5168a231c7216a67938a1c8773278c515868520c101864f18a2b13ea287c2c982230b4e16a44a98a23142a02bc4bf805903723b2436f8771127e0ee4513832308be01840cc8cf693c7133c4f1897e93eb25fc4f189f51421284e1548a1c9423156451749e39456278c5124a0d945e27d615489f4939b0cc44e649f59e8228724f1c9f513c628b24fac44713ea254c1118a2d141a111c5124a0d837a1a8c2c98f8894130aa410f8a1c93eb1a8c2c9923093d728542d98a2293c7278c2aa8a2e93c70aa41108a1c939b1a14348845d238127062b49274822305ec088480da0b60a442f082de897312e440647dd8076409c7ee42cf859e1f747c7489d8d5218dc2c4889c936f26dc56c49b98a3a26e24dbc22311c7430c55b47fba3ca2692309c7110c250e267188e25071238ba3c7c38f25311de691584928daf3c64738441b8a421fec72341c38ef21e3a097c41b025d06fe25d818483771b5c4718d0c83071ab425a858f058d05a60d9808502d105c60df9266821f070c4e181bb166104360e28183021a043c0b848c7936e337c46349b79a9a33ec0b18e1e93672ed422a89fa91372f3444d418b8316412440648c1874e0e943354539949e23021ddc5390775261e4e089cc825f015409741c3837a070c4db41239536264c551843f024521e650d8879140d225e39f84bd082e462a0b8c89702e10f861f083f71cd9260628c8f9b179d25ce130884492671ab433248e39a46238a48fc6570e01225652a8d908fd322543f442339bfa0934119483f907e3b0a48dd29b11d5241e1ae8dd8920b180c2c788cc91e714ac8b948d5940e2a845538a171ed62a6237cc5210432151429787fa85a32b3c51182d1158113de27b86f8919b009c18088ca9193146c49448c1971a2942456c4dd085522661a58d5a90fb1a24811447f963e02aa03fc47f00fd21e655d82d31439218610a8909246d21164308cfc904f086492c4123953e2a8c54a812315010ade2b082b68f9f439c163408f8a2a023a21ecaed15ea2b74579843d15d107be0f787ce904307bc41081b912e520860f787cf13d520764a681b714c91fa665a8cab071a31b20bcc0a502f21fa2402c33111dd1fd64c183328fdb3394690827319b91f3e0e088268c1f2a7c54e8a81154a183c54b44f5814a010c27a47c38c3e16c23e0d167130d09463d18250816f) (q (ReplayFast.packedGroup 6 0x6b604581ac89eb022c0b7888702ea06a20e0c0af03810dfe109837e8483100c12044ef83723f2a205c0ed1ec510264a389d6877317fc30282de81f7057c07d89fb11ca26ea07dc0fb01fa2cf217bc3fb07fa35a2174c07901490b9e04586350c5e15143a1801685cb0f8c55f425584aa3b2a131c78f1cba0e0c73a4213a09a4964109424d81162232120c4011ad1069e1a58cb0833b022c31c83be8217098412682631a61036e2e883f301b6439207cc3b9001902368b984fb2109022e0d38f0d1822090428c819d0216022c2058039179e1c3437686db05ce42ac1c082e5011a0ba413380f885d321f460040f98a32305c0b18be7189e013409a82f701f2267a046c039011a15fc0058c0117ba099c20442e587020b9417490d318b6307a205c1a717e1022e0d38bf101160b9e0ce85fb0215022e6088241033a042c5ef8c030116312c1cb90aa8117146460b804d21ba099c5e7870d0db61c14395871100d20e3417b91970116036c61490a918a109061208c5e834f042c292819d227902de35b80b713fd067608581a706ba315434a835908520672171c51920dd067637b8689021606741ae8eae82af055c4aa87c085830e5c27a42318a3e00ec0f087090f96160a085c10b0581022e60b804d05ce0b8c12782812076079c27784f10b3e3b4c118800b01161b6402c840b1395160e1c985828bcf10548fb42c19e1a0b02085c08302162fe2129c25320fd0fb620a83ec887310e452143ed87b2008489f41c7838e05f2031c98100c610141f68e7e82f320443f38178885f226463e42f585ea10ba018c7711a6a00c464645ad812205bc17f87e68acf166c1064513920a22f2083c515020e133227ac8b50eae004400988dc89cf14643be8512856f146415b4425a112002443944198966294a204c1350209041e38587d10e1a00f413985d1020e2682011c023136d0ef6085897284171254105437d821613d21bbc10b081107be41084cf03dd02f62d680bc80f3088c03c409f8086027c0ba810b0ec1030e21880c2863f117420c42ef8a6e24820d5c02712a1038608580e0817f169c35a83bd07863a1c0cd81ab017e139c2f188db082e4382122c36f051508a60238ea280f70df403d8376836b154437d4157836206cc0da894a810312d4356858f1f56498c84c807902ae118c22e835d0fc608f432487170b2a020442b90491eba245410888390fee1d7c13e8784810312d41ae823d08ba496404083a102b6237a0abd263096a1ab42c790990ad60764177841b0e2e1924898831f047902e62c7872f0e2e227203cc0b900f2428205cc9e70b1e02e4054909913ce01e42b581d90af22b5410c90491fa249640ab823b1116345c14582df24aa1be442385370fae27dc36487c701ea2164812873d02ce346a0e5cad510b502e610c856b03fe008405c842513ce01e411481d902ae09142b381cb147a179a2b3c503113a26d2212c9e703b2163c43b856b03b2243a03cc21900f108f671f8b8880f33f4432480790452232c03c856b24b2412411e885716c908f6236896f00f315ac0ec86590cbe01e47e88157047a1484419422589ba12dc23540798ad642640ff8079103e0734101c46500fb15642334079a13215ac0ff802102ae49642458203085a08a40ec857900fa1cfc4618593048a140c9058641030627a4097807903960a5c5b189d280fb01f432f856b03b21a4430e841d084a01e40e68896840715ac0ec81c521320864824820303fe3f443b99191035a004400c90451a121a044618235083a0892199c21102ad08a6293856b03b2426432a865b0e2e0b7c2f0821902ad05962ac816505c60b9c82041658ab2059410b920682cb05942e4855913d60ccc114896115e22bcc91c8a888667156410f920682cb05941ea855906ba0a6c2338fab0ce6092c8a987f485370f540f2cf4108cd05962e490e70ab22d942b385211ef64404776864103ca0d741ad829b139a059214dc6ad08ba208a0b2c42d21ce19042bc90410d5e405c10f869b014a188c20b881d0536218c4ea8d911af6368c6cf8d9b0e3e40ac6c187f10cc223ec13a833302ca23aa4eacabd1bbe282c5788a2115e62bac24d8f488537092c6d089d5053623d45ae41e58b92156429091010af2278c4f59041202e087c052881d0452332c6d28dcf1a36379c02681e515e223d457949eb9e4e428411349e38ab2273610b904092eb087c11086af173e25d47a0914f173a085c41a89cd207e2c6a4e6c9cd202e295a4e6cf41173a126c5cb479f8c823bb4211828a884f098455e44258b1e0c043cf4341884e109429d83408ee300cc01e8c7c838307047e0877093133c9c113498180c626f243ec55f071a260243dc521194226242ad4861966e0a8c4f84809805200320b2c165030a003219fc909067e218234cc129051d1a3e055889e88f73fc44ec830883471a0c3458691030d042e0d18c6302161a3c34c8c3707de2f64628410b9822068c63180830d32042c6148699186e010423d90cc8d1f068c34786890ccd1ba60bd83a5242d1a660d1869916b21ba234cc1a70d12067434a8b5918aa3abc2fd8ed10b49068e17382e3034618e442d42c18146421a0d1cc550d12068c2aa8559210e418422141a3804e069c34c868903461a5440482c1084e211c83e8bd9058621f2404cc550d12067475785a485af) (ReplayFast.packedGroup 6 0x2fcc046803f0452314c0c68c39080e064a114c3ef07e630e43748c04807f00fc61c818d811a00dc5f983a5008a490a01fc08d18ca06346308515006e2fcc2608c13008208a4629803f062a1d2c3c184ef189a0e7c1c5403f8452314c1c28c4d08ee2fd42848f5b180a1334386875304ba00fc1c28c4d17ea14241c08bea84bb0e14626838108ee3c5408d83ed18ae320c5f04229a012139c1378c30807f057c0bd8c05007e1064615408d831a318462e808d045230e41c79031047f1eac3a8878d182508a601b8bf318ba02340c68c610a4a01143ab8e8907023c8c626408d98ca10041fb84051872315c5ac8c04806f31940c68c61045231746098395011a30142028163099a09cc01b408d847e315c33e8c3906da314c12e8c4706ae023211fc3f7059a1ebc387823e84bb19f461c84c509862d6462b83f7059a1e942fd86bb068e3bd45f0422998ca0634630836d18a60da462b8c13045230e41c9825f180a039c1c38c4d23ce0f64615841504ba311c4238abc84530db462982c10452313212fc36d18a6145404184c106060e4c76084070eca1d2c3a8847723ce1cac3e88c2b04be1dd483f82a114050da6609836918720fec01d851507260c543aa870f010610b44118c4d06da314c7bf825d07810da61b68c53058231346098229898a0da43b7870f0dba0e341b68c53007213347bf90b5045230121b6c36d18720e1c626853f18ba0e7462b83e520121e1c3878c13047f08fc618453f872a400a1cec39721590e1e262838686db00ec1b6438b88ee2ec2114c24b02be08a21c3c5150f910db61c987bc80d301a426284c107163ca440e42cd872a40c20c6cc65031a0e1c1b68c390a360d1c5f982cd189a14fc1ce85f08a7f146c1a382cd189a15a401d8f1b18a62d9429f86ab1166170c2f145f18cfa31721b6c38706ba0db222bc38107323d2c626436d870e063463284c1097e2fcc62b836d07020e641d18317189a31747a583f70ed61afc3d59009103a128c629901918090db662b818d17e60e1c6328675189a01a4349862b068e131426084c3097e115c3ca87970f061f841b684eb09e617c2349c3ff2242301233ac5c9082102862f180a11eb6105c23c857e870f1d3c61c869318ca146c41c86750802317440f8c050d2620e4632851b0cea0fbc166883318a60e1c42b8847188d215e20a9112908f0d2c5f0438798ca146c34988390cea0fbc6298387097e17243208f5b13fa2bc241cc18d17e520ce349874f031a3194411cbf31872315c28d83fb0ce91a4e3498c4c904317dc7aa481f8e9e1a4c0c6876518c9207626084bf07163ce23bbc75102c644423b2cbf3189a30e428d84070ce91d3e349818d18ca14a45f98c4d0e9e422c62e474f898212fc1c58f4b0ed61eac8b98c05080a3ce2349c18d18ca2fcc349893f18711a4e2b4867d18ba0e742e48b648cfb130425f8209072210043a74675870e3d2c3b2911e89432fcc62e839118710f068f38c2a85d3206c5f0427188be1ac42fb418d831a0e84612418da15e313461c8c65031a10041f7840718ba314c0c9cbd9180906360c68c2100de1e0c3a5876b0f561afc3e88c650b924024629819318ba2f646188c0504e21ddc2fa83470c4a1de20c9c4c1097e0e0c250418da092086c2bc808300f20ba40c680750ad63ddc34983a116c9063633e84c5031a064c33a84bf12f63b845df42e9a09201e404185790cfa1314260818d032619d440f82e907420f0440e89791dc22ef240fc21b20910ba67d582e8903b38fc32980791f2a3e9c48b481b898a130c027834b065113be1c28f6486cf13141b483670edd07ae140824f03d504fe02c84ef1f8a04fa408c5ad1b85201e320860312491c4e38980e88fef098429e92c303ba14740198cb68feb186c2e247f1a19e0f5a3f3d04d044d1f4e85680a28e5f153c30b872e8f1f1174830471d804e0efa346c51921f50c1e25a83070b1a009c268c4d111110c1e25a86ad060e020433486450c92455468083b0860f29d47e382270e3a1a3418382148e3b1f9c3e98027096a1ab433485890e3a1fc41df40638f1e018c58e8d688fe30d7426f47e79f8e12d453a86ad0cd6120c2e48081044e4a1c27247d7965e26fc14e8b208fa7163c25a852b0cd51f0636282268f1f018c4de8d6907d635aa2d6cced0726374a045c08b0b5902e604580b882f3022c0bc41a38116068a23dc08b08f50efe04583be8ef3022c43d411181160442030c08b00c1061e04581868dab022c36a47738116228a1a8c08b06a1136604584d88837022c20d474181161d02086c08b021905c604581708ee3022c3bc44938116124a3b0c08b123d0a2604582888143022c050464b8116192a3a1c08b12f91cfe04588a082bb022c0ae47398116201a074c08b01d11cde04588fe8e63022c46d472f81161f4a2b6c08b0ad91c9604588d08e3f022c4614571811615c22a1c08b0a851b9e04586e681d7022c075471781161fda31fc08b0c7d1c56045881a8e03022c3f3468781161a1a0d4c08b0351142e045850a8b8b022c2e242fb81160bea098c08b02611bee04587428df3022c39f46f781161ce236cc08b0e6d1ade04587308d43022c397469b81161c922f1c08b0bc5177604585dc8d2b022c38b468981161c522f2c08b0bc90c2604583088b3f022c380458381161a822bfc08b0d35))) (q (q (ReplayFast.packedGroup 6 0x11b201fca9d133a0a8c5664037a1ce148472388170ded00567d5846c80130a844a240058a46177416f4003802a000c00489071871000e0028c570606000c1ad80370a4614dc31c80a30ab5002662b800598262f84002803f07fa0d3c09b8008807f30e40028015006e130c25f90b30a56011462e83f9007e0d1c5f0813708b21e543ab90af1d121e0c1c08c611eca3132002cc05000a000c12f80368007000c6234005885a000c00a8037000a177c60280431eaa01c404f80d70d3602fc20f8c2c81af005401b85df1eaa009c07380430056436c04f8bd917a2138c27a86831fc902fe00a80370bbe3d540218003098a01dc03a86190d36107c5ec8c271892307462283830e41027e0e48bd080e300540218071013e05d45e84071802a009c0738043000601c40158053188d027e00a80370bbe3d5403780bf033e01cc04f40bf802a00dc2ef8f55000612fc0d6841f17b231241fa8afc80df039c0218bd1004e05bc0ba8883084204ac0d6400597c204f40ce8c13008200146294009898612fc3a688b6800b130c25f83e308b2130426187950f321df43a883c909da0c4a001c06f00120c8c01b8003000a177c630835f011a009c211408d8e3a19542cf4005800a314a001c08d00de002400280371872315c6298be10a2e000c2ef881b189a1aec3a587b119aa0e3c6028c6718b902360378009108e30f41a68bda800713142618517070a13bc001878306521d2c4b5406f806e148c5f0808d00de00dc0028c53001230e41918015098212fc01a834b10361aec3a586390e3a318428b91ad062231341c7807718ba195c32e84770d422eac05f8378811b002461c8be1006a0d2c40d875b0d761da43a580d680df0d1c01b800518a6177c0048c39002a2f8401a881b0eb61aec3b4874b01ae01bc6308517235a0c44626838f00ee317423b808d21c101be01b865b0caa1a546128595189a01bc61040d7802a13142608381062213ac28b836518c20e846264009801200fe01b852b227a0052004c347002a011401b852b17c200fc85787591d121d6c6308381031a3132002c015000a011401b8fcf00122f841a387670d7a00fa002c0051871002601b80152166317429584c5215e3a2463091271899001626284c10986035c1f1834901be0f2c1e480050011037e26284c30efe1afc35e8751064e0ca4274914881af037c1f483f101fe035c0c940ff980a005401b8c2b18ba09d484740df81be1d2c35d82e881bf00dc26084c301ae3cac0c983cb0792001427685cf06260d2c62b8bd317ae09d494240d78efe1af41744009801213b495d832880d3149c32d85890a160b7a00acbf3006e01a4602813902c2318406b80151856076c74b861701fe18d42b680de8453195c2bf40df8c6a195c34a801681af00dc0348c05002a30ac2f08275202500565f9816118c204e401b80150a2e131411480d701be314c92087c9189908a65f9816118c204e401b8069180a30c400a85171826095438280ff0efa08a475a8c52845313042618edc833b0d3c5f04161833a04e6618813918ba005418184a117e6130425f8167047e128a09ccc3118ba2fcc0b3801507d2314c1fa8c5700d2301401b85df210a311c18184a1108e304c00a8bf3098a130c28f918d0fba1d2c0038fee80d32fcc00a803b098212fc09c8c61072601a462e84030eee2fa2034c03700d2314c5f98015027231841c985170bbe00ec29186570cba1a540138c3105be05842b9889b184215d46264139806e198401b8bf3002a00ec18184c1097e128462e840302c604e425187ab0ea20c3c1a3871c833b198401b406997e6005401b83f11e561afc3a887a118c2198400a83f11e561e043d4830317e6130425f84a11e72317200ac037187214ac00a834717e601a418c8037033a14ac4798381072e301462e8c6117c2058c09c825d0b6e08a212ec4c50986156c60c852d0a6e01346238c130d8e0cba09cc0370982130c25f86250c72315c1fc81390946116c3cb87a68453130425f84a50f561f342c0419d8a562442034c015068e30e45f98027045200dc4798c05189a3184845819d18ba315c1fc806884532fcc07fcc4d06ce304a00ac22917e600dc61c8c0504ba005462e816304e6471c5f98c5d02c609cc26284c109860b3407f8a6b14d211740ac40ff97e631740b180370982130c07f911514c229dc626839502b231848eb8e8708210b360b184bf13162f8409b835d18ad09ce01b852b098a130426184bf04e60c5c1838a6d10d229ec53c836f066e40a2139c4c5098212fc52c8a5d205e296a00ac01507020e5c1d18c4d18c23d2c3b7870f06ad005601b852b180a1d6485691c70026005462b8be11f76314c2ef82c124d243d4626880502b200dc26284bf175e19841c68c6084bb057c5f9803704e6315c1668c5d04ba0d748e3425d870209743d287af0f061c3c22b8c6106af2f3c60942cd897642b2139cc0517e600dc26084bf04e631745f08fbb18a60b043308c4d18c22f2425d8fab071a2eda139cbe1085a122c8be8c0507f212fc09b8a0484532fcc01b822904bf30e41ac88f28453311c61c80371efa0e045f0803f0eba1d6c3d587691e9631341cb8c5d045230c212ec4c1097e1292114c4c1097e059c25241938bb2037c1e8418d8ed23d92046c4170cba1cc201fc4c509863bd201bc03718ca) (ReplayFast.packedGroup 6 0x1514466408b8976019401f802701ad01960758065202e1e2c25d8db7011642e420780951d2a0a52032c129004e03ac80b8fab13de052c259887101be089c1ea8c9308ce069403286050cae197404e81390d32221c13b4065a02e089c0af86e10f121b148af827d12ba42fc03241a58252037c0fe80be8297405c0758129029605f606f82268297022c85c821b0b52052a045cff1011605aa0a5c2950d8a06640d28e9506ee4a22094d0170f16052c08b80eb02da05f40b5812882fb052c07581170e3e09e414683391d1e2f0a0a5c02701d6052c0be809124aa0a3a048c173012e024417f87008443195c32e857e82fb03ac013814b046e08840be81c524a60a520bec0eb038a08d43709129079a05f2110c173012e024444182ff0c7d052e0e2814b1fe204a614a80270252223a107c81921fa2c52100c6a9007e17da0fec117018103de09081b900b203da0e3c3db07aa3b8a0dfc297239e274a06fc0df0a96155c0df8555004e071c71389db03fa1ad475784df0332066c25480a30b8e1db41cb873f001e004c38c850907ba0d020fec9f3075626ca0e3c1c70146155c37f85cd0b8e088406f854b0a8206fc2e48555004e07f42ae82df0bca240442d41fd8b6e39c449c8da4838f17342e382210146037c2a585410aae06fc2e48555004e16dc18c913d0eda0ec40e3801106d61a2442d861b1ce2332c6d2855d21a907ee28e887281bf0e0406f400992d200244ad41bf837e028a0f9c38f1b4d071e2e48541004e0ec41b8800512e106fe2aa85570fa60656183846c830300f40f9417584c60e220a8c3d508d1053e31c82bd24061dca0a6c51b1699052637a819482731f0c01140bd9cd636a46b38e3110a6333a04ec09d0c0a00fc4f7409d813a1aac05e81390976037e06f80a282733fa48948184817b076c04e84d1013a3afc051409d813a197405e409d807e405c04e90790309027609c809d012a3fc401f81db0292113c42d4149807e410a09cc03f0bc2076c09c8ff32476464c022822703ee0b7c303923b007e3eac11a85470a6e2d3c055885882733fc42f09129251204e48c98013052a092209cc9d91fe2178480b87c1135502f608b8ef9027200fc32b90790afe405c11380bd0e66053410a803f202e089c05e84bb022e3eac8af814f0c4205220a7c5e10492004c01087590402140431192030cda204c820414d83b605347f940bd8bc200fc30384bb0272076c08b8be5017a26ac124814d83ee1b5205ec4bb03b6271414680bd0e72083c0628379105905264388467241a481a09cc5e10d0a053409c41178cc2196c32a8527011615fc2e28f7b0292061408b85e1225204747ef8d17044d045e08b803f0caa196c04582190a4e15fc05485c51ef645443b841178caa196c04585c5022e195432d808b0afe149c01f811d0bfe085c6fa89f88293195432d808b0afe17142938f7b007e026c04a809d0292405c4558227023a17fc4da41498bc204e608e8117a29e089a045c11702a2198404581851efa00fc4e088a9202e481a075d01710b5022e08b85db004e198401f80eb02ea05bc021813901a21c0404d808b09b2439c311413981d644940a7907d218a052401385270cc200fc7d5815f0302162441d84dd1d2e119c09c418181d644940a7907d218a052408b85270cc200fc7d5815f22020df47f991290272107423341399cce39bc72c8e2d181637ea075c14f02a2060409c81810cc2202c0a786910cb607140754181837e087c0df86610302006c0a786910122025c293811702a244047f981490cb600fc7d581c704961adc6fa41c780364314013865b0cc242bc4fc82770db221242339102837f045c0a885270cc2202c32d914f1216089a0a8c5890a4e009c26e85db007e20ec42f414f8bb61a4401386611792132488685690a7618747fc8185074209620a4c03f1f563f3208bc02706a100fe300803f0caa009c08b8587096e171208bc03f0caa180c35480ff007e009c33085fd0c02180c08e84970b4607147bd809b037e41cc08b814902a2011c6d9414d804e0eda077c02701dd0476102811d07bd0526008814c81d308440fe403f8d5200fc7f986490c0603a403a88f901fd03a601f90450c063fcc32480e91d2e1a0447c883081df0edc11340e9807e053c8c881c70d5217f47f48649004e18040a4403f804e17f4300901701d200fc0c2865701de052631786890b761d82077c0e9007e0f348c8403f829203a480b86a91df2009c30086030d0207ec12f89d91b1a00fc1d988f3110a154c256403f8c061a043548f7d0e6203bc01f425f81d2180401381490c061a0480b86a91df217f424584bb0cae3e0c398857f092e0f7c01f87df0c1d052607490170c02180c7d586150c623fc425d8f830b7a22bc01f40e984be405c3548ef9004e17f4300860304e60714048809b01a24294074872d004e17f430086030d5218e431787310de215142ac86450aee11ec24b81490d1d09ce2fe86010d5218bc17d82270de20f7c322856d0aed097e39b915480cb26147388d1b1cb2226c71640038006019212ec0030cdd09560018ff4847f000c753419d80061f120cac0030df9064e0018194831b000c3ff41618ab2110a09ccbe524d104de2ff8605086103fe2cf824c81bf155c85540d78d52193a05fc5c924062d9204fc5890b1a14dc20d40718182)) (q (ReplayFast.packedGroup 6 0x3de07b8ae5134e4a3c53a8349161d03de0df8b05134e048421f829d001a3f1c35684b514ea259c56c80f715ee0a8c8178aa909ca2c2457f8199028a03f424a84730d720cbc559429d934e0d8c58782a90baa2b62138c20b15fd06fe4d380eb001a0cd4554833304e22b6456a808d037d09c6554827116162bfc7b7829d158e2d0c55b42719552180c13843559e820d261548ad886672c3c150833286730a84587433585320cce1ea8ab685ab2b6416a8aa915660ccc8f088e28667067c4d3832f85520a74587927d156d0c9e0428af285df0bbc54e41919b522af47184141828206442d7420b841619dc045432588461bda15ec2bd091109ce166835e81b30364140827285eb42e420742d585aa0032031c0510faa018a11dc23b203506061f58180811710d404540f7887e03da0e9c1d305e907f629b81fc813b045c04e406584460192185c57105bd0bfe1c688d68307009c0c1410d821a4642147c235051d0bf6042896885df02144ac42ed88c60bfa174c04f20e106160c2880885cb045c0068f1f00510b0e13382611a95096e4f08dc284af0d1c23f403ba2fe240c242402f80763e84644802f19c1095635486370afd08ee01f811484670d6c2f3422588de42da0dfc60310a106be58389a912d2276c57380f715f106861b888ee80a7421428183491652014c32541958c720d740ca90aa82af14dc1a4413f8a6e069204fc7e7011b027c0468f51032e3d0480b86af004e085c2ac85470a5e030400287170cc215ac2b485890ca20b0c052800d010e00a470b907d225208ca04fc08d0a423d440cd81991e82405c35780270ab2151c06085ed013e1a442b28423026e20342ef85e1022a493c23385a504b625248df8aab0fca20a204fc7190ad20012046c08d1ea2066c35780270186027c17383be813f148401387cf0906027c1e1408d8a423d440cc87bf0d5e009c10b80c30a5e02343e789dd0e8e199c2c486430bd214141aa401d8a1a13fc2c8401b801e007400d92190f39048e02082ec810b021400640c381d604fc05c80270cbe196433085210d2a02fc06f8e291dda1bdc88086410bee0bbc0618157178615242058123113e281c39e4123842e048a0abc65f017202fc330865901be38a437b85f71dda1a5401386410a4203b4061910116ca03ac48b813f22463d54174883502ae25d443a8b8f13ba340c1728d1882af037c17e889f03423454492413f804e196409f858b0b0e1fd209fc0ed0cc204fc0608778827f02e432f86591c521c8a08fc521034902e6112811f0cb2009c32f84b50b1a119405c411f87aa12ec25a858d01da009c32f86590cc2055c7a881af044a02e410b848b0af210b403886f70b2608ec0df89a5091610b42c981bf15fa10b42c98339085a122c806800d15c62a3c55a80fd015a047c09f423b9616269c55b811f15fe259c0068ae500b20502112c58d01da1984107c559018106fe351912d09a9055e2c6858f0b1203b4013865f0cb219840ab80b90d2e03020abc5890b1e009c32f86590d2a0b7c07684bb02ae12d42c68661091615e421680710dee15642c981bf041e283c1128ab31ebe0c9a112c64d04760cca107d025128103b60138661044601e456a806500fa03b4216820f0b12163c25a83a9044a1c7c08a83cd0a92345446a420f8cb2197c03e80ed044614847bd832e81db197c330820f0bee212c03e865900f22b54111802701721c8c31e861101da249483089d081db01e432f840b01da095483084d684ab088c0328661022a095c5038d4b194e04d44c9420f8a4201f4111865f0cb21a8203ec22300fa2b542ac8551041e1a447bd80a9075249542e0420f8446019417f89af00f2009c32c85790df208641078621107616944e8830b1c2a0954559430b94fa385212ac5a511ea0c62107c9af0446122c2bc87c70d924a9410741778b32166c545407d82ee088c56a865900fa38a437b847080fb05dc03e84af0b120d6c2908ad5004e11843a1883f136905de290865f0cc22b5425a83250df618243c789fd0a120f5c2b4855d179a0d1c111806500f2031c2bc90ad02ca086418583cd0ca224bc43a81770fee2acc56483190e0a1a742cd82e10e3609543a2867905762e9a185c3bd12ba15245508d3d149a234c19a851d061638ca1a8c5450a250d361d08eec86930d6c82c43438a0213e40d2434195022a9c4ac923915510ce64ab89650ec6259a19bc9a7128a264491c89a4865f1bdc194c69503490c9e56c8999159611448124319a3922a4a18bc6550cb6177403443138d5a198426f42ffa4c6172429086ad20c244045b282ff22ae138c187c19b05fb0bf411342ff8d5a41842e4855905f719840ef42e9a3ee0c6c05541a581be156a05bc6c90f8e3e2c05b414b834a052a166c5251182429215ec3e11cd20f9473b4297921a015a139c7110e56200481d426399ba35441c98d66831b1ca40c6425f8a6e086a12cc6550cb615fa10dc0df124d00ee01d8035008231aa100c26b22f631da0fec35b124d06964e482a90685052e4e38b688253399c73983f31ac503ae06f8064811704848f1406581161564032408b8116019401f86a9202e3eac07585450a9e2144100863d119a15e432085950c2e122c7f98597100e0a5c4e9889f086e4092075c03f0d52153c31988510df61642045c065011600fc2c784bb01af) (ReplayFast.packedGroup 6 0x21608d807f010a11dc07584bc810b000407580a506ba046c33080df01d607e432e82f30a8e1614013820b0a46220404283b90616085c43c408582361984105835d1de60d6c1a386390aba406c125800d1e3a204451888d91922077404281b30e0a33bc68f8d0f0e220754171910b0a1e097208dc00106ba082c0a287f901d6029203fc14506ba082c03f87f9023601dc7a0845d00020d6c0528be502fa1dec87a904d06f5046e0a2835d041605d403fcf41000205f426d8547028a3d04000820b06b60d7431c8523131a4134780822d04561e2c42d8379192604e2000c21f000100ee08d8f148003000410c8547002e088c105835b06ba18e421685230bda216c01d896f00ca1ab417886570926454c054857f0c1201fc1688ac91566166434e8cd680ff24ac78a8880807745d434885ab1019000600b820b06b60d7431c821f00021fe478088bf10b500062a3821f06b618e4291800122ea1a442d5880d10b500062a3821f06b618e42168523000219fc01d8f0300ca0c7c01388ad0bbe0b7a01dc2230a1a406c18080a900ca19744d7857f0c4202da000c5230c720d741ad820b002e087c2a3807f02ea08b47818f150a1a00ec0008e2f02aa119c1ea899a82ab127c24c80651315000600b814b000235941c78d6682973a646674001802e031c1a380010da61b343aa87070296145c8a381f282970d1c73a8403116e36a203fc07f02ea08b47818f150a1a00ec448806f071e03d64268cce80df32b409a8d508077119c021806f007501fe03f8efb026a019491a84bd004e240c0218bd902a901fe04182230b0a3c5403f88bf09661f1c364899b1a2a03d435180fd0296050c4674207876a072c1038e511b5222ec6e941cb839638c2105c35b068e082c11b8517048600c418887550da6093c1618abc849f32346cd90971a69090e11b820b0c720d6c1a3852320f2081e6fa8517157a081a11bc20b06b60d741a386390a46388c6568d91009e146486e8d5120f2072a105c14506ba0d1c7188e19084e36a2103cc8d1b3635ec6c187b10a620a0476c874a839732b46c88dc31bee00cc140824f0c26096a0e1c407085d06fe7a08afd042e2a344b18f41003e058491c41b18c0619240c4880e831f0cc446541898186199a0b4c08505fa24c449a415b8552268a08bc1170149054e17b9270827f14941ac813e828b05240a980170a8e051401383b9022e1624052414582a605242a3866102b6009c1dc85690289056e0a980270cc2151c2ac81490a460d741dc83130b1242947c18fcd06a505260a481538e3a009c17341498ab2196c12680df0ab2005c04680270a46108c2b285e1120226d2096c99d134a23dc4c8410f817203ca07fc3d3105a217a01bc5211ef600da079c2fb0ef102be11b80f280fb070c7154049924a090a00bc12d00fa052400b804900ca42bc56a8079022a21e4324815311961d7c3c24049844605241a6807d002e120c14590af15aa25bc09683470af21ff40b2809b013204544628d4b0432043a00bc2230292009c03e812d0cb6045c32a869501fe04547ab85a90846005c024809301ba02ba0a4c07d025a461408a8079079a345456a812d00fa461443c91eb1a95043e0878223106e45840bb8a3e825b15640964145868e22a41d68164825b072c0a2807d12de088c0a486832172416c0ad879f052a04b492a834508ce09ca0adc877052905262a3814500fa148401382c6828b01f44b780a90cb6045c32a85ff04b20f540138695221a119c24085a51076021c737411f8a6e047a095c535023d02d60b580ed0dc102be10f89b480b304ac92a80b510d5007e00f8559015d007e045815f003e03dc4b38327014a269c57f80fd15e62b94182805918da0c6c63440f7934e03dc56c82a3155203dc45280af004e02a406640f79e82007c579808b15fe127c0af8b0b053a087c585801f15e6022c57f849f134e03f40df8b05086a06c40af8967064e134c3da87b90dea1b8c0c78168815f007c579808b15fe127c4d380fd036206fc5828b0f05522b640578b0b08720a9c3da82a115521bd455b80cf158e050c0b48ad512cd02be5878355134d022e075800c803f2bfc04580f71616007c31289a7037e009c15482a708ce2b6455486af015e16e4323800d0672199c3348a49156e20ec13a8290815f269c00f81bf160a0aa456c862501ee119c0458b0b08762c240c483c7091a2b1c73d8ad10e8d022e0df8b05003e182c4d380f7161610ec0de848b095e290c57f8b090f6e1e44045401f837e2c144d380f7161610ec0908b0f05aa1acc197800d003e2b1c057848b095e2bfc584814508e63d843db87b30f221e6c10540af8c9200344d381bf160a199c30185fd15fe466408a815b07ae3a6c584401f961e0cbc00682d50d6606fc58289a701ee2c2c21d81210286007c0578aa90c060ccc57f8473161212bc18640af865e00340a182dd05aa06fc58289a701ee2c2c0de812105a6087c10b896715222bfc056849b02923d1200fc32f001a269c07b8b0b015e2aa400f8afe815f2c3c197800d02860b7416a86b3037e2c144d380f7161610ec0de812115aa081c3018967032e0ccc26a8eb70f6e1ecc05787910f362bdc3f7827116110cce24584910cce191c584432fa02e0b5607580f71616003414e849b15fd0a7656c81bf160a269c21d82d51ebd)))) (q (q (q (ReplayFast.packedGroup 6 0x364401c80830ac214642bc8c3504d2078c79887050e161c243c187d10f9643dc7178e0505763b342cd80990be6021c71540998c4e18a411f40939b223f9c7024087a3ce294c7128f010449021603787d880ff41244a1407b99a242b45ac83a300f631f42028ccc80f742b45ac8201191a01ec1d1839900fe021463e8ccd02123322042ccc518f60604660407fa15a0e9c5ac8c8d00f60e8c1c08ccd18fa3364100851d03c61c343d68163079e328c529846f094d01ee85683a718e1017e0138137062e027a02ccff907b609e2016d27102a638cc1ff8d50802b037c002885111e20232002c02d043e0014000802d1e4e00547e64005805a085c0a280011e4e005406f85ed000a007c1ea80590ff648e4004402d802a0514496800581be007c00a85ed000a07b401685a500be1e2c42d889300fe0c6410c893703de1f9491989a9160e19ec2cc8121082601ec57c407f8d46166c2df8f97131d01ee19191531225017e016821701be005400085ed043e017a016c015000200b4793878a805b001400a800100f63d0442d802d02da454c6808fab096a00348fc8f7d240e26143f48845088204f44cb402d84ee1ab4002801510b608d4074807b04520054291824b00021a2c194834720c2498c03f81c9014a481c0b48ce518e216d40168cec80ff0004757407b802a00048ab885b09be1384341923c800b037c00a80010a46001403d8219007e085c42d8c93023a08543e0819b109d01ee00280df0002262400280012141001600a85a501be007c2f68005010601ec10c8909042e224c49b86a303821f9457c407b800a00542d280df003e00042f6805f018e087c3c5885b0632224c43f859b00f6481c7388da51996373c4c7857b027624a203dc0d301a220f400a85230126026423a809b0996113c06e8701051e0dcc07f40758632166c449849d124604b202fc5a5003e0cdc11382eb00b20b842cd805f161a1fec92f8b030d3a0a9c0dc80ad0c1604841e2819d0c5a033c3f987eb158a064c78782be80bf166c0de898e80b3255c54787e51525001600a85a5000200141028e711a3636946f38f31049600fe10b878a800b00542d28001000a39c448e8d1b1b4a379c4638e14800b037c00a801f0002148c002821f079a49543c583190b36043400a821f1126122c06f801f135e210a002c5a5066e10247fc90790009005606f8015000200fc3018115081100562a2862f0a46017c00a821901ee00fc10f84cf135e20bc0b0807502ee263a00ac03f00be007c2a281450c5e148c0db8027002a01d402c848b08f501d624b830880bf017c03a80c71e82000403d8737061e33da03dc0270de101d6000926d1289017e2a285590c5e148c02f87bf0e5a20340cf81250e6e1944301911a80bf00fc01385450a4617f430186f106022bf411d805f13861cdc165810b1a95017e90f80fd020228da02cc9b1108500b60198ad300bd00562fe811d061100166fd8de71cce39c470a82b71b49000600280df03fa01640008523004e00542f08347032a05141c08206802b06840da4005800a01d4125802d00b2151c1a38015032a037c0fe8145004e00041c086390a460c042ff83b90d5e15743348f5103ca066421580ff073e00bc0c8868d1d76364203ac00501be18e429186af042e124a002c0050c721e2a002c02d00ea01642a380df000a009c00083b9061e404203ac01501be07f4002863903de10b42338e63016d00b600281450002016400a819500fe49641d7807b228212ec758802d00ea12d42ae904f068e037c1c0842d066e02f475d806e80ff01ec0a28001032a01fc1d780750c72197404288f9049902160a2800100b2065403f83af000a01ec25d891500ea12d425780270a8e413c06f81fd0c7217fc1dc81f704ee20ac124407f80f60004257911c80f700540ca80df03fa0514000837f0765016602c814523da18e406f822b004e053c1a181fd0a46021202cc21b0c7213da00ac5df0c72404c0a2802700020054483805924d246e40da822b08d9016607880e704ed00562ef814501be009c000801515a249a420b80131d560ebc1d9814f0cba15b40da4015828a000425783b306ba23cc0c2400580023f1c002822303fa18e429186072036119c28885df024e22b40cc8058800b088c0fe80010c7210b40a2801506ba00141d9821f075e49740548fc722ea26bc45f80b6800b088c0fe80010c72087c04d8223085a02a47e39175135e119c1ea80b68003001400080158c72086c299850706861dcc4b7846c800b0014000863900290016000821b0c7213dc38e85330a0e0d0c281877304be148c03f8151010e01ec78184b1000a4102043c087198611b2043c24b238e02140438e4f199a38bc1a5891a810b3fac35684e508d2066445688fd20fa09da03fc001043618e438e85330a0e0d0c3b9825f08da3d047f5891302f9001631c80010e3a086c299850706861dcc8e387f8800310b4291835d06b6082c000802700fe046c3308085209a04e40e584bd0cae197423b83750d2a001416f83b90b4e178405288d9022a1e8c1a041cb86b60004042904d202e05f20aac3f1199104e61ad808500fe009c29188ef0bbe467433f40858002046c330820b06b60d741a380851df63c0409c809d02f622541289235146204d42ce81ca8273046c04280010cc2082c1ae80a51e01) (ReplayFast.packedGroup 6 0x339402b86c307ea198468e4057800e0d3c67283030d86279437783fb07fa3bfc3fc8d191a423ad466e404f86960ba2007c00f000e0c0c672802f0a3e0a9c0f1870d0ea6015c0278d1a80af115422688b6809f00040078d210c56346c0038ce50a3e0c0c01782a703c61c1438882a10c4a31c409a804799ba33b406f8d21000e0c0c9288d0f06b6492c8428d190cf21682007c00f18e204d466e8ce5000e147c68d80011a4209a43c9870b0fa2011c0278cf300d6257c687834b10de100402b8d1c80d7348400383031a3219e489b40579a36076c31d80010bd6294c05084230ac5013e0008d210f261c2c3e880070a3e0c0c5f7804e808f33940008d210f261c2c3e880070a3e0c0c5f7804719e6013e12984010cf234740298d0f028e33b2023cce50002348413487930e161f4400380471a3a10042fa40478002348467287930e161f4438487cb04d22aac02381db01be001c28f81231a3217ac4ca83db12be108c23c84171a1e15fc0d384db018e01c2023cce504d2001c68f81230bea2ffc68c84011a26265423b8d1c801f04f46384007801e33740038d1b000a348467284cd0fda0ffc38587d10c5617d2007c0051a4233e413280071a3618ac681803900d6347c28a804719ca14f44dc870909e61f2c79983812485001e0008ce51a42340c28e80071a322d641ae8cdd0fda1334382870b0efa1f4406d40079a0634845ac835d1b9233743f68c71001e004c2668b290e0a1c2c68786bb0e221f4403983db14a617ac2068417009e001c676852d0a6640ec76f827f00ae09242028ee51a3a136c236404f9a062d641ae8d2119ba13343828dc900261fb438587d100e60f6c20b85eb14a631c40078b291a1e013c39a85250a3a189431d813510e60ab415780c704fe0bac1248ee5023a03ba039c35d1b92003c5948d0f16b2337428e8cf30162174c68f88031a3a0b04689855f03a633b202bc3470072348468180b11a0642b41c08d1f05b633e2015c0430e02034c06880730a9a05bc071884905ea00ac348861f00ae0a5c122828f02b90306002827c817b1f5405840b38b324752058c0b1016602de00b85c9041d02ce05880170cc20b92058d08b063a0612056c3e707ca35a204ec8ed11cd02660e19246812b0f541ed90391d49024e72583ef1ca5021e00b807d00060d1c06388d91de644d42d640858f160a644188aac81071aa40d8407f856a033203ec0051e4101be001803900db01ac29280470cd6490c1839093064212e45ac89dd1f9a346c6d28e5905fe39c2035c0270a52448c00b800509063e0c2c685890a86030201ec21f037d00e62fd800280671f54479866a800f14940d24003800e377c0ec8d91000a38cc001862504d2037c0198521220200f403f823d0422192412a40338006001471980330ba617446fb8e2b14a623f40e38653101d00ce0028e331b2209a400186251371000e01c80051c66000c28085370065016e4d68048800732b46c880051c661e4c38287830e22000c27c80391c62370c02685510066016c102821703ce09fc42d405b800e377c92c81ff2282389400c90ff1a0500ce6e18cad1b221e4c38487cb0e0a1c4471880071bbe388c109910b040a49648a08e251026157c79940039b2232b401980391c620014719800703a230d40d283471b86013443390f120e21e4c0dc8e2d02661c141ad86bb0e22388c12d8531065a0cac88582871fc202cc39380030c1900e66c880051c6614740038ddf0ad61724290859104d202e46e1807f047a08141588cad0f260134382870b0e221cac3e8910b03d207ac711852d09e237dc08f85f923e60d6c15e40079c0a36440028e3304c207b401c8007155609e44dc85d100f9001e00280071c62364413080270072063c01ec5c91c66364407680b90cbe19640798cad00661e4c17c870b0b9e17443e883251c5617d4410802c8073001c71885c90c4a00e471780ed021d00e66c880051c6614740038e310b9214f438686db0e0a1c6c61a801f007238941a68eed1a0600bc1c0913880733d343a482bb0b360262005c0170181001e6568e051b2200e4019851903c21c1438d805b0ac207c42cd870b0e761cac388803d00da340c61a826105ae001c6fb80e51b220984019851903c21c2c39d800500de0b640af8e8c800f09840fa806b0016001c0f88bfb03ae07ac14185d7031a0832037cd9104c200cc28c81e10e161cec3e882d902be024a036cd91006600e428c8f2e80b7364401985610d8100f601c85611b2214646a8803d195a099c03781e30e0a1c3438587090e361bb436887350f9642440fa81f1000e002c058806d00b604140d9825d01961b7c3728f0f0fb615f46bc8567050a0ab202cc27d1dc500e61588087000a00e402c8e2b04fa3b1a02ccd911c6602146a84039800a38cc6c88269010e0ac42b0851903a230d40728039214e092417985cf1c0a0aec16489b90e0a1c243e580831d9900e604380391a06010c0028e331b2209a415885610af2016489780dd023201dc0bd809502ea2a7202cce331b2209a416487090f961c2c3e8804303b615e47028f33012605ec7178175230201dc715884900b1024e70280431c6636444a98bd11c5e460471540879bee0acc7024083854a026201ccd9100ce00e471982b10a3238141598df7225235441368919018e027201cc0931bee)) (q (ReplayFast.packedGroup 6 0xc0128c430e1a1d4c0028d690412224401a834708120e0400d8262806b00941118011001e00dc01880030de603b407a40259c1e00da00cc037003204d401282c31a69009612580a0803332341308ca4802300940088c8d0032092c133811118f9006600c8011191a034c06880250062000c621870d0ea6018463e8ec1000a334200cc031000600446468041009e0094076807d043e00dc1c08efb060a00640f090eb0e1601943e88ba9008631f400282670bea3342008c0250432087c01b80310006088c0638135006a01341de8d350a3e015403b839f08fa07840d3870b1ab61f441dd83ed1ac201644ef8d6902622ae4008803b0f15016612582a30109015601b8135004a0ef46ae80ed01ea157c01892351a6a000c01a868c809b009401b83bd0811009601b80310006088c00289dd004a0d1c02a8135009a10244488d3504821a9c1c0838f003603d202ac0310006088c6468ccd19a21004353838102960e0c7768cbe809b03440698583008600144ee80250062000c1a7834b009a39bc02a8e4e809b00144ee80250062000c1a780d101a6160c021804d1ce6491c02ac157035a05bc089404d800a2774018800301a2034c0128035009a310c3868753069e160c1a38223080205345f48381070600642a6870100aa006c7768e5880ab1b5c09791c2809b010c0188003237a469c6d581570a3610040d6816f0a9a2f441c08da31a860c52012c0310006031c027803500aa013402e86d30d9a1d543838c431b4e36ac200802480ab35ec6e88dd508022afa025c1c5013645441e68686808b098c2039228806f0154075805b227601641118045001e0f3492a821f0432001403980b5006e012c14a86ad02e1015602c824b000a00c402a800280b7030402c4037932200dc00689a50b36059c675405981d600144c981150a9101560638dbf194a386c6c4804d0a3621ca022c00513ba087c10c8031000626644c9804501d600344cb804b22a6062c42d404b933200344cb804b16a20242025c999001a265c5a8808310b501160638dbf194a386c4648d88806f26444cc82cf134900c6022801d006200142a4805480630074022803104ce001413e8992806300140188da51b5618ac1ff801d0a9232340638d7b17da20943674031808a149400e8223018e0d7400080310a92015401b8c8d1af62fb436586cf01b21bac6c1913d24aa1efc02c89cf21e6368a01bc00106ba14942a480550062012c03d8cd1215a00dc667404b8002031c0258dd515a62fb2025c0c70a3a21cc212804b009a28c41f98b291b9901560638c7d1a6a34fc6b4804d03f5011600e840906ba42ac111801d0a4a10241ae80451a6a00046b4913d001e31f43c9870d0db6031c1c084471a8a01e44138038808b00042a4835d0a4a04d403d8cd101ea42b401bd13d0446031c0078037011e0e5c6664039818e34d46b387bb1ab900de0638c7d191a333c65f8267098d00761818039000a01b200dc01d006d004642d801100aa03ac111801f043201d400640118f1621fc0088045003605ec39c8173012e02ec2108f1508ee02ba00dc011008a0e6c00d886d0e0100460088178808b01140218ed4808b03ac38080a7008a00644708017240e01f440a8019018e3bec91a8895026a418a02ac1cd09ca1a0c14a403b84ee02a4146822104f9006e00d802b05e242841ad803a8037087c00d402b8032087c470821f010e481a00dc8e10033088c1a3805b00320734925800507aa00ac068806b163e06a434c80550036153413e871280d70d1c02d83d500d500ae1118347039a02fc1a18f2501aa10f49328f008033088c1a3805b017e48441a180c70006001410c821f07aa01f423589f71082095c8de80ab248a332c3c5804b0032015443981ff0812379c0158231001d016e02d83470c2e416c85c854507aa2c7c002800324920c143978aa080b7016c1a3807f01a2185c85c905b09fa1cb41ea8b1f000a267400680a306c20ef457583db01fa10bc42a40a3868e185c85c83d508ca095a03fc0d300b7495410e404f80fe0c0c111804f002e016c01c800f18fa422c666817f02c60032027c07f0432333c11180c7000a334464682690146003c5e784c70e1a1c2465f86db0f96496464f844721ee0e0466690ad217e013c63e40a3800a0b3203fc21f00fe24f4048c55910b501fe6468ad50122000c4f286c3014602a400b807f11c1028e1c080031df6052c7798a0104ee31f48f381548123009c6528c8d0006088c0028cd104de2afc55e83fb070202446658017006d02460018ef30296264c0488111233231f2050c0eb022901ce11180f680d711a4055405b802e0c7202bd26f07de101c6b0404f99a232fc66582c1020e3322023c00f000e0c0c051400f98e2001c672851f060600bc02b8d2104d2078c38587350fa21c343a9800f009e320c6878d1b008e0ab40358ced0502257c6794047800e339428f8303005e015c690826903c61c343a98c831a36003c0278d0f06b6016c38287110c4a0a7c08f8047000e320c68d800f19ca013c687830310a63b0468c83811dfe0fb43fc405b800e339428f8303005e015c6908269001e123c3158d1b18e2013c687835b19ca015c6908269000e147c181802f03c61c2c39a800f055609fc676828119e6123c312873b2496016c67c40578002001c6388d1b069e) (ReplayFast.packedGroup 6 0x73c339400b8de6000a000c00108c6003c7a086728003003c7d58115001a010c35684e5009e26742558aeb003200040058021166e2e6c5cc88610ce22b343818b6a804342ac57590671ac20a24047400b800242ac575845f0042015c005808880432cdc1538ba080370a4c4da40198032003c01080b68033009c356800f003213940cd80130a42018200cc01b0185003e007800512660064321864500c9006602d80270c921a2c00c8fab0072122c02c86ad04fa44ec18d87311e022bac4ce8f41001a03f45668983055200a40128b6d00a9016e84180010cd5006618384b5076629d43568fab01c2013400c800500b50066356801880b746cc6e3866304f6018c7ba40598456003e02c800e8023149c00985b300b9003e007805b000d003e0038f410022009c35680010a4202fc650812b0652003c03188b8802301ac00840418b960102035c027023d00667f88feb0031013e25a804e80d3037c03c406381be01b2007c0df001d018606f915a80af037c925404181be0102014c0df1771006e00d802880ab1a9435c403781be00da029caab004f00143548851004e006c0c4404f81f6003201ec1331d6d00d600d897e8067060c00340298b9201c200fcf27000d006e1768006801f0204003400b9eb6105404740078b92006c0078007009e19242c4858f00160f540298037003e17a200dc01b0d52003c027892c8037002c0038589001e163c02985c9009e00dc00d801f8cb619542d880828017001c007800b0b9200dc009801100aa163c19d803b0b6601fc03b806a8017001c00785890b1e004c008833b1162002c02a801f0bfa11b200fc007001e004c2c78011067600ec357801b8172199a008c0130b9201d2005c0550b9211840a2800a801f004400385c9003e119c02a800f00160044003801b0b92007c2338055001e02e4241811f0785007e003801b0b1e02e403488cd090645c2008c5c9000e02e40098351028a002c4fb846b1c2a03ac0088649058a018c0398b008023172400380b900260d440a2800b13ee11ac73780eb003e199c3578011001a01f4449849102b5007e00f80290c8e05142e488cb001500a62908005003e035c002801f0b92047c0398037209a004c13e80331275007e25780068027001c1c08145007a02e42c7816b003e190c32480490026091a00fc14513ba00f42e485791196199c55586ad0d5e002c01a811f00ae45cc18e80eb0052007c51a8a33016628da02bc003234e1a9c0e3808c807b00f47a0805900ae015442e846880af37d401e86b100ae1f8c272819923f61f5c02a803d0d62015c27281c9022a02c40cc91fb0fc6052402c8987113e179c047405780b2030a01ec14900b2361c05e800300c20ae42e48055023e442411990db00ae00f43eb406180b2001c05e80031b0e00d41c09247234e1a9c20080b900c100d602a842d0b9215e400f80351676121c59c4061999a393c1c080bd1b4e000c1a58abc8043149c02a85c900c21b9a009c0130042229a02dc0c32105016600280b680ab001400380550a8a016202ac04f13ba27e2027c5c900e5006e2e4819b018a3d4401b4007800e172400d864121ce013c290835d1dda016c042807a809f021c00d85c90ab2015200dc5c90036001e29085c90b2215a47bd90e700de001c002804701221aa42fb85591a660cf407580ab009d024603785c90b2215a400380bf00f70d1c03888a902c901be0758038800f42bc181800500de001c04880eb0a922f0c03d4091800a0c0c037818480d317242fe865500d201d2047c09900050236049834b0891022602b800280bf3eac01c400f801e017a004c00f0011021e0078116804f009c1984085804e0c92041c027077101fe013825480fb003c0d7407b801e0bba03cc00f068101de013831680eb003c04f4073801e0232038c00f05f501a6013806880db003c3e0406b801e01c2033c00f01f1019601381b480c3009c0d1405d804e061a02dc027102d0166013889c80ab003c0ef4053804e1372027c00f1069013600789148097003c8274043801e2532020c00f1b2500ee01383008073003c0524037801e089a01ac00f12d900c60078944805f003c4b4402b801e255a012c00f12ed00668aa856f10c9005e06f801e802314e4525400f8446031c0188003006e00440078019004a00ac017801700f200d428f8b730d4e2af46f0844b0a6e047c6f3801b0a42012c31d8633022a459438a4035806e323409e8da5005e005c0158011043200c40018223018e001400d85211b5635ec076851b236e0eb48d383bb0a6e047c3198724805f004410c8031006a0ebc92c807d005600bc111800f018e00e46d48a471afd00e60088005043200c401a83af24b20ecc03e802b004a0064111800f006e000c0638b730d4e2af46f087450896014c6f340358056004410f9255006e481c10e894e8057088c008800f0062000c1c98035006e333c09e88af07023c041c88e7500fa36a4063821924b2069c72883ed1cd6009400c8deb00ce02240af811518861c2c3e8821f13be39e4301802b157100d6018822300220e040768eed1151009600c82230022003c01b80310006009462180050e1a1d4c01a813519a23b041048ef301da224201ac0310006009428f80110432088c00780c7006a2dcc6a2807924b200e201ac031006e088c008800f0032))) (q (q (ReplayFast.packedGroup 4 0x1fea015c217001900a601b8021800200340188017134a008480b90548043166c887400d801a0004547400d804e2a4c006803680230a9c007400d93220044007802b08a6405c34f800d002e00840678a8505ba050c5468de30f6a1bd424d925b0282032401e401180222a32010c0211321004e0508012803b0074012c005002500861508a828037009c42d401984f2361c00740138a9209f40074011811617bc125815f020604540028d68801f00045508053154e1114312803f00d1000e2f4866480030004808819b096a29d400780030cd6120c009803300820f0a001c027000240440cb9263096a0c1c00786ad2036000c00c86491fd63454008914080331ab40078001060e12d4013800324c63eac53a9011033200642c78ff10036013488d4019804e13dc01d8669002200da001c145076500060028001001e3c9c00c87850032000400186ad1d5e06640078fab022a0564012869100421fc409f8428804b000400186ad02b200942928740804b006400780011e4e009475c89b4804b00040078fab022a027400c826b086604a200cc019000500860948115015a23a46b040198ab242aa001cfab001e00047938005022a00b4013878480030014856800f1f5604540108001003200e402280028043017c7d58067008d0006013800f0002) (ReplayFast.packedGroup 3 0x2c32004c00513ba0004004800b10b60f54009400b88e200260058001004e216c1ea846b1c4e0022009c5a5001100461258010801f0814010400d840a00a2001c003001d002e01a800e801336940028019003a002400280128013002c006800880170f5411a82390012085c002827d002a009c00d88e1016e151c2a88023012a24bc0288a870096002c0dd401b868e0d0c0558b1f1f1a0cfa00ac3d50002080a006c2170035002601280331d2e002401b801f0e06012428184fb006100260198037002a3d04216800d002e00b40044033800a00cc01b801f00733d44370923c806700dc00a829a80631abc0d5402da472)) (q (ReplayFast.packedGroup 1 0x1e2ac800a800b3f34004802b002e000c91c82a71619000e0008007000a002435780390e06000a005c0090056009c00b84432472005c57189a5045e) (ReplayFast.packedGroup 0 0x8009005600140018027005e004400640058012001c0158005001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25169 : (runProg 6 (evenMask 217) (s25169,get4 s25169 0) p25169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h116 h126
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
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1074 u86 86),(R (R Z5036 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,Z6138,Z2153,Z2153⟩,⟨(R u126 Z3002 126),Z7626,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4272 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1343 28),(R (R Z5313 u22 22) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2342,(R Z6744 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z7839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z475,Z4576,Z475,Z475⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6993,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩,⟨⟨(R Z720 u94 94),(R Z4907 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1924,(R Z5733 u106 106),Z1924,Z1924⟩,⟨(R (R Z2777 u22 22) u62 62),(R (R Z7216 u82 82) u94 94),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4024 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5079 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2235,(R (R Z6323 u40 40) u104 104),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z7726 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z295,(R (R Z4304 u22 22) u86 86),Z295,Z295⟩,⟨(R u28 Z1404 28),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2369 u62 62),(R Z6791 u68 68),(R Z2369 u62 62),(R Z2369 u62 62)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z519 15),(R Z4652 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1763 u106 106),(R Z5514 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z7021 u40 40) u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3524⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨(R u63 Z2826 63),(R Z7270 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1282,Z5125,Z1282,Z1282⟩,⟨Z2252,Z6562,Z2252,Z2252⟩,⟨(R u63 Z3140 63),Z7762,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4392,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,(R (R Z5355 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6857 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨Z1814,(R Z5568 u106 106),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z7062 u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3616⟩,⟨⟨(R u15 Z767 15),(R Z4973 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),(R Z5839 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z7351 u83 83) u94 94),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,Z3765⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4156,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u28 Z1299 28),Z5159,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2276,(R (R Z6647 u40 40) u104 104),Z2276,Z2276⟩,⟨(R u126 Z3220 126),Z7804,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5376 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u104 104),(R Z6907 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3394⟩,⟨⟨Z688,(R (R Z4790 u22 22) u86 86),Z688,Z688⟩,⟨Z1873,(R Z5636 u106 106),Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5003 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2137,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2137,Z2137⟩,⟨(R u113 Z2947 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3911 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1142,(R (R Z5040 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2159,Z6162,Z2159,Z2159⟩,⟨Z3018,(R Z7696 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4280 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1355,(R (R Z5318 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2347,(R (R Z6754 u68 68) u82 82),Z2347,Z2347⟩,(R u127 Z3252 127)⟩,⟨⟨Z484,(R Z4596 u106 106),Z484,Z484⟩,⟨Z1727,(R (R Z5409 u22 22) u86 86),Z1727,Z1727⟩,⟨(R u113 Z2534 113),Z6997,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨(R u15 Z727 15),(R Z4912 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1932,Z5740,Z1932,Z1932⟩,⟨(R u126 Z2787 126),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R (R Z5083 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2240,(R (R Z6422 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u28 Z3084 28),Z7746,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R Z299 u86 86),Z4320,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u28 Z1413 28),(R (R Z5337 u22 22) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2376,(R Z6839 u68 68),Z2376,Z2376⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u79 Z555 79),(R Z4666 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1787,Z5532,Z1787,Z1787⟩,⟨(R u113 Z2573 113),Z7029,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3543⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1970,Z5777,Z1970,Z1970⟩,⟨(R u127 Z2841 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4100 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1287,Z5140,Z1287,Z1287⟩,⟨Z2256,Z6587,Z2256,Z2256⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7769 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z354,Z4408,Z354,Z354⟩,⟨(R Z1496 u94 94),(R (R Z5361 u22 22) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3341⟩,⟨⟨(R u15 Z634 15),(R Z4738 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨(R u116 Z2684 116),Z7102,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3620⟩,⟨⟨(R u79 Z788 79),(R Z4979 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2104,(R Z5848 u106 106),Z2104,Z2104⟩,⟨(R u116 (R u88 Z2898 88) 116),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4174,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1303 28),Z5166,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6713 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 (R Z3227 u94 94) 126),(R (R Z7819 u40 40) u104 104),(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5382 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6921 u83 83) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨Z693,(R (R Z4797 u22 22) u86 86),Z693,Z693⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u113 Z2732 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3665⟩,⟨⟨(R Z940 u20 20),(R Z5007 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2141,(R Z6026 u68 68),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R (R Z7470 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3988 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),(R Z5052 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2212,Z2212⟩,⟨(R u127 Z3045 127),(R Z7711 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z275,(R (R (R Z4288 u22 22) u86 86) u106 106),Z275,Z275⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5324 u22 22) u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2352,(R (R Z6759 u68 68) u82 82),Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z506 u76 76),Z4612,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨(R u113 Z2538 113),Z7007,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,Z5747,Z1942,Z1942⟩,⟨(R Z2802 u86 86),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1259,Z5091,Z1259,Z1259⟩,⟨Z2244,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2244,Z2244⟩,⟨Z3100,(R (R Z7752 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z314 15),Z4340,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1447,(R (R Z5343 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2383,(R Z6843 u68 68),Z2383,Z2383⟩,(R u127 Z3296 127)⟩,⟨⟨(R u28 Z568 28),Z4680,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1796,Z5538,Z1796,Z1796⟩,⟨(R u49 Z2610 49),(R Z7040 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3559⟩,⟨⟨(R u15 Z759 15),(R Z4958 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1974 u104 104),(R Z5797 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7283 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4126 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1291 28),Z5144,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2260,(R (R Z6630 u40 40) u104 104),Z2260,Z2260⟩,⟨(R u127 Z3165 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4432,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1503,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1503,Z1503⟩,⟨(R Z2475 u40 40),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),(R Z4749 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1840 u40 40),Z5602,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R (R Z7130 u40 40) u104 104),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4987 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2109,(R Z5954 u68 68),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4254 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z5173 u106 106),Z1307,Z1307⟩,⟨Z2300,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R Z7825 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4504,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,(R (R Z5386 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R Z6960 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨Z704,Z4836,Z704,Z704⟩,⟨Z1900,Z5705,Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z7163,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩,⟨⟨(R Z1045 u22 22),(R Z5012 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2145,(R (R Z6074 u40 40) u104 104),Z2145,Z2145⟩,⟨(R Z2986 u62 62),(R Z7583 u94 94),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5075 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2219,Z2219⟩,⟨(R u127 Z3056 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z286,(R (R Z4296 u22 22) u86 86),Z286,Z286⟩,⟨(R u28 Z1397 28),(R (R Z5329 u22 22) u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2359,(R (R Z6773 u68 68) u83 83),Z2359,Z2359⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z510 u106 106),Z4632,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1759 u106 106),Z5462,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2548 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3506⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨(R u63 Z2814 63),(R Z7256 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4080 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1265,Z5112,Z1265,Z1265⟩,⟨Z2248,(R (R Z6543 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u116 Z3111 116),Z7757,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4356,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1455,(R (R Z5350 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u126 Z2390 126),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3317⟩,⟨⟨(R u28 Z581 28),Z4700,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1800,Z5543,Z1800,Z1800⟩,⟨(R u113 Z2632 113),(R Z7048 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3595⟩,⟨⟨(R u15 Z763 15),(R Z4969 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),Z5814,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R (R Z7300 u40 40) u83 83) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3761⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,⟨Z1295,Z5149,Z1295,Z1295⟩,⟨Z2264,(R (R Z6636 u40 40) u104 104),Z2264,Z2264⟩,⟨(R u126 Z3211 126),(R (R Z7798 u40 40) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1525 u22 22) u62 62),(R (R Z5370 u22 22) u86 86),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R Z2479 u40 40),(R Z6884 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3376⟩,⟨⟨(R u79 Z659 79),(R (R Z4785 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u116 Z1847 116),Z5606,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z7136,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4997 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2131 u106 106),(R Z5990 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R Z7390 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4264 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5179,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2327,(R Z6738 u68 68),Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R (R Z7832 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z466,Z4560,Z466,Z466⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5395 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨Z712,Z4878,Z712,Z712⟩,⟨Z1919,Z5723,Z1919,Z1919⟩,⟨Z2753,(R (R Z7179 u82 82) u83 83),Z2753,Z2753⟩,Z3686⟩,⟨⟨Z1065,(R Z5019 u76 76),Z1065,Z1065⟩,⟨Z2149,Z6110,Z2149,Z2149⟩,⟨(R Z2990 u62 62),(R (R Z7605 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1075,(R (R Z5037 u76 76) u106 106),Z1075,Z1075⟩,⟨Z2154,(R (R Z6142 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u126 Z3004 126),(R Z7689 u94 94),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z247,(R (R Z4274 u22 22) u86 86),Z247,Z247⟩,⟨(R u28 Z1345 28),(R (R Z5314 u22 22) u86 86),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2343,(R Z6747 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z7842,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z478,Z4578,Z478,Z478⟩,⟨Z1712,(R (R Z5404 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3467⟩,⟨⟨(R Z721 u94 94),(R Z4908 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1929,(R Z5734 u106 106),Z1929,Z1929⟩,⟨(R (R Z2778 u22 22) u62 62),(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2236,(R Z6408 u94 94),Z2236,Z2236⟩,⟨Z3068,(R (R Z7734 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4306 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 Z1406 28),(R (R Z5334 u22 22) u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2370,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2370,Z2370⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z531 15),(R Z4656 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5517,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7022,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3536⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1967,(R Z5768 u106 106),Z1967,Z1967⟩,⟨(R u127 Z2834 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4094 u76 76) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1283,Z5127,Z1283,Z1283⟩,⟨Z2253,Z6566,Z2253,Z2253⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7764,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4394 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6858 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3326⟩,⟨⟨(R u15 Z621 15),(R Z4733 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,(R Z5569 u106 106),Z1815,Z1815⟩,⟨(R u116 Z2681 116),(R Z7067 u83 83),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3617⟩,⟨⟨(R u15 Z768 15),(R Z4975 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),(R Z5841 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u116 Z2886 116),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3767⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4160,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u28 Z1300 28),Z5160,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2285,(R (R Z6650 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u126 Z3224 126),Z7810,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5378 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2503,(R Z6909 u82 82),Z2503,Z2503⟩,Z3395⟩,⟨⟨Z689,(R (R (R Z4792 u22 22) u86 86) u106 106),Z689,Z689⟩,⟨Z1874,Z5647,Z1874,Z1874⟩,⟨(R u49 Z2719 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3654⟩,⟨⟨(R Z889 u22 22),(R Z5004 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2138,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2138,Z2138⟩,⟨(R u113 Z2952 113),Z7459,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R Z5043 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2162,Z6166,Z2162,Z2162⟩,⟨(R u63 Z3024 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4282 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1356,(R (R Z5319 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2348,(R (R Z6755 u68 68) u82 82),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨Z485,Z4600,Z485,Z485⟩,⟨Z1729,(R (R Z5412 u22 22) u86 86),Z1729,Z1729⟩,⟨(R u113 Z2535 113),Z6999,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3493⟩,⟨⟨(R u15 Z728 15),(R Z4917 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z5741,Z1933,Z1933⟩,⟨(R u126 Z2790 126),(R (R Z7243 u82 82) u94 94),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,(R (R Z5084 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2241,(R (R Z6423 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u28 Z3087 28),(R (R Z7748 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5338 u22 22) u86 86),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u126 Z2377 126),(R Z6840 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u79 Z556 79),(R Z4668 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u113 Z2575 113),Z7030,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3553⟩,⟨⟨(R u79 Z754 79),(R Z4952 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1971 u104 104),Z5779,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3746⟩⟩,⟨⟨⟨Z88,(R Z4104 u76 76),Z88,Z88⟩,⟨Z1288,(R Z5141 u106 106),Z1288,Z1288⟩,⟨Z2257,(R (R Z6602 u40 40) u104 104),Z2257,Z2257⟩,⟨(R u127 Z3162 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4412,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1497 u94 94),(R (R Z5363 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨(R u79 Z645 79),(R Z4740 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2686 84) 116),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,Z3632⟩,⟨⟨(R u79 Z792 79),(R Z4980 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2105,Z5858,Z2105,Z2105⟩,⟨(R u88 Z2900 88),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4176,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 Z1304 28),Z5167,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R Z2293 u76 76),(R (R Z6714 u68 68) u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 (R Z3228 u94 94) 126),(R (R Z7821 u40 40) u104 104),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2510 49),(R Z6922 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3417⟩,⟨⟨Z694,Z4813,Z694,Z694⟩,⟨Z1896,Z5663,Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z7158,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3666⟩,⟨⟨(R Z941 u20 20),(R Z5008 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2142,Z6030,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R Z5054 u76 76),Z1171,Z1171⟩,⟨Z2214,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z277,(R (R Z4290 u22 22) u86 86),Z277,Z277⟩,⟨(R Z1390 u92 92),(R (R Z5325 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2353,(R (R Z6762 u68 68) u82 82),Z2353,Z2353⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4616,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1736,Z5427,Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3500⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1943,Z5748,Z1943,Z1943⟩,⟨Z2806,(R Z7251 u82 82),Z2806,Z2806⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4064 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1260,Z5104,Z1260,Z1260⟩,⟨Z2245,(R Z6532 u94 94),Z2245,Z2245⟩,⟨(R u116 Z3105 116),(R (R Z7753 u40 40) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4344 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R (R Z5346 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u126 Z2384 126),(R Z6844 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u28 Z573 28),Z4684,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1797,Z5539,Z1797,Z1797⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7043 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3582⟩,⟨⟨(R u15 Z760 15),(R Z4964 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1976 u104 104),(R Z5798 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7285 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4128 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1292 28),Z5145,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2261,(R (R Z6631 u40 40) u104 104),Z2261,Z2261⟩,⟨(R u127 Z3166 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4436,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1506,(R (R Z5367 u22 22) u86 86),Z1506,Z1506⟩,⟨(R Z2476 u40 40),(R Z6870 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),(R (R Z4752 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5603,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u116 Z2690 116),Z7131,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z5959 u68 68),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4256 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1308,(R Z5174 u106 106),Z1308,Z1308⟩,⟨Z2318,(R Z6726 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R (R Z7826 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,Z4514,Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5387 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3451⟩,⟨⟨Z706,Z4855,Z706,Z706⟩,⟨Z1905,Z5708,Z1905,Z1905⟩,⟨(R u113 Z2744 113),Z7166,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3682⟩,⟨⟨(R Z1046 u22 22),(R (R Z5014 u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2146,(R (R Z6075 u40 40) u104 104),Z2146,Z2146⟩,⟨(R Z2987 u62 62),(R Z7586 u94 94),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5076 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2224,Z6310,Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z288,(R (R Z4298 u22 22) u86 86),Z288,Z288⟩,⟨(R u28 Z1398 28),(R (R Z5330 u22 22) u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2361,(R (R Z6778 u68 68) u83 83),Z2361,Z2361⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4636,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),Z5464,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2549 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨(R u63 Z2815 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1268,Z5116,Z1268,Z1268⟩,⟨Z2249,Z6546,Z2249,Z2249⟩,⟨(R u116 Z3114 116),Z7758,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4360,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1456,(R (R Z5352 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u126 Z2394 126),(R Z6850 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3318⟩,⟨⟨(R u28 Z582 28),Z4704,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1808,Z5547,Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z7052 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3602⟩,⟨⟨(R u15 Z764 15),(R Z4970 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R Z5818 u106 106),Z2015,Z2015⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z7321 u83 83) u94 94),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4146,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1296,Z5152,Z1296,Z1296⟩,⟨Z2265,(R (R Z6638 u40 40) u104 104),Z2265,Z2265⟩,⟨(R u126 Z3214 126),(R (R Z7799 u40 40) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4452,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5371 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2492,Z6893,Z2492,Z2492⟩,Z3378⟩,⟨⟨(R u79 Z660 79),(R (R Z4786 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u116 Z1852 116),Z5615,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2694 116),(R (R Z7138 u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4998 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2133 u106 106),(R Z5991 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4266 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5183,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2328,(R Z6740 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z7833,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,(R Z4564 u106 106),Z471,Z471⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6987 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨Z715,Z4879,Z715,Z715⟩,⟨Z1920,Z5729,Z1920,Z1920⟩,⟨Z2765,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z2765,Z2765⟩,Z3688⟩,⟨⟨(R Z1070 u86 86),(R (R Z5022 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2150,(R Z6126 u94 94),Z2150,Z2150⟩,⟨(R Z2991 u62 62),(R (R Z7613 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R (R Z5038 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2155,(R (R Z6143 u40 40) u104 104),Z2155,Z2155⟩,⟨(R u126 Z3009 126),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z262,(R (R Z4276 u22 22) u86 86),Z262,Z262⟩,⟨(R u28 Z1349 28),(R (R Z5315 u22 22) u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2344,(R (R (R Z6748 u68 68) u82 82) u83 83),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z7845,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z480,Z4584,Z480,Z480⟩,⟨Z1723,(R (R Z5405 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u113 Z2532 113),Z6995,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3488⟩,⟨⟨(R Z722 u94 94),(R Z4909 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1930,(R Z5735 u106 106),Z1930,Z1930⟩,⟨(R (R Z2779 u22 22) u62 62),(R Z7222 u82 82),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2237,Z6410,Z2237,Z2237⟩,⟨Z3071,(R (R Z7741 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4308 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u28 Z1407 28),(R (R Z5335 u22 22) u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2372 u62 62),(R (R (R (R Z6832 u40 40) u68 68) u94 94) u104 104),(R Z2372 u62 62),(R Z2372 u62 62)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),(R Z4660 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,Z5518,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7026,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3540⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1968,(R Z5772 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2837 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4096 u76 76) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1285,Z5136,Z1285,Z1285⟩,⟨Z2254,Z6571,Z2254,Z2254⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7765,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4400,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1494 u94 94),(R (R Z5359 u22 22) u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6859 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3328⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z5581,Z1817,Z1817⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z7075 u40 40) u104 104),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3618⟩,⟨⟨(R u79 Z786 79),(R Z4976 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z5843 u106 106),Z2029,Z2029⟩,⟨(R u88 Z2889 88),(R Z7356 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4164 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u28 Z1301 28),Z5161,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6651 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 (R Z3225 u94 94) 126),Z7813,(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4476,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5379 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u104 104),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397⟩,⟨⟨Z690,(R (R Z4795 u22 22) u86 86),Z690,Z690⟩,⟨Z1892,Z5648,Z1892,Z1892⟩,⟨(R u113 Z2727 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨Z935,(R (R Z5005 u76 76) u106 106),Z935,Z935⟩,⟨Z2139,(R Z6006 u68 68),Z2139,Z2139⟩,⟨(R u113 Z2953 113),(R (R Z7468 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3980,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),(R Z5045 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z6184 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4284 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1383,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1383,Z1383⟩,⟨Z2349,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2349,Z2349⟩,(R u127 Z3254 127)⟩,⟨⟨Z491,Z4604,Z491,Z491⟩,⟨Z1730,(R (R Z5413 u22 22) u86 86),Z1730,Z1730⟩,⟨(R u113 Z2536 113),Z7000,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3495⟩,⟨⟨(R u15 Z730 15),(R Z4918 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z5743,Z1934,Z1934⟩,⟨(R u126 Z2793 126),(R (R Z7247 u82 82) u94 94),(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4052 u76 76),Z35,Z35⟩,⟨Z1256,(R (R Z5085 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2242,(R Z6499 u94 94),Z2242,Z2242⟩,⟨(R Z3092 u52 52),(R (R Z7749 u40 40) u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z308 15),Z4332,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R Z5341 u22 22) u86 86),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2378,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2378,Z2378⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z557 79),Z4674,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,Z5534,Z1789,Z1789⟩,⟨Z2594,Z7032,Z2594,Z2594⟩,Z3555⟩,⟨⟨(R u79 Z757 79),(R Z4953 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1972 u104 104),Z5784,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7278 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1289 28),Z5142,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2258,(R (R Z6603 u40 40) u104 104),Z2258,Z2258⟩,⟨(R u127 Z3163 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4424,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1499,(R (R Z5364 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),(R Z4742 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1827,Z5600,Z1827,Z1827⟩,⟨(R u116 Z2687 116),(R Z7123 u94 94),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3633⟩,⟨⟨(R u79 Z793 79),(R Z4981 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2107,Z5866,Z2107,Z2107⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4180,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1305,Z5168,Z1305,Z1305⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6721 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 (R Z3229 u94 94) 126),(R (R Z7822 u40 40) u104 104),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4494,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1630 u24 24),(R (R Z5384 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2511 49),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨Z695,Z4816,Z695,Z695⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z7159,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩,⟨⟨Z1023,(R Z5009 u76 76),Z1023,Z1023⟩,⟨Z2143,Z6062,Z2143,Z2143⟩,⟨Z2965,(R (R Z7473 u40 40) u104 104),Z2965,Z2965⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1181 u83 83),(R (R Z5073 u22 22) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2217,(R Z6232 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3050 127),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z282,(R (R Z4292 u22 22) u86 86),Z282,Z282⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5327 u22 22) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2355,(R (R Z6763 u68 68) u82 82),Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4624 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1737,Z5432,Z1737,Z1737⟩,⟨(R u49 Z2546 49),Z7012,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3503⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1944,Z5750,Z1944,Z1944⟩,⟨(R u63 Z2808 63),(R Z7252 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1262,Z5107,Z1262,Z1262⟩,⟨Z2246,(R (R Z6541 u40 40) u104 104),Z2246,Z2246⟩,⟨(R u116 Z3108 116),Z7754,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z328 79),Z4348,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1453,(R (R Z5348 u22 22) u86 86),Z1453,Z1453⟩,⟨(R u126 Z2388 126),(R Z6846 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u28 Z579 28),Z4688,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1798,Z5540,Z1798,Z1798⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3585⟩,⟨⟨(R u15 Z761 15),(R Z4966 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z5800 u106 106),Z1977,Z1977⟩,⟨Z2855,(R Z7286 u82 82),Z2855,Z2855⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1293,Z5146,Z1293,Z1293⟩,⟨Z2262,(R (R Z6634 u40 40) u104 104),Z2262,Z2262⟩,⟨(R u126 Z3208 126),Z7796,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4440,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1512,(R (R Z5368 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2477,(R Z6873 u68 68),Z2477,Z2477⟩,Z3372⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5604,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z7132,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2125,(R (R Z5967 u68 68) u83 83),Z2125,Z2125⟩,⟨(R u49 Z2927 49),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4258 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1324,(R Z5175 u106 106),Z1324,Z1324⟩,⟨Z2319,(R Z6729 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R (R Z7828 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5388 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6982 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨Z708,Z4859,Z708,Z708⟩,⟨Z1911,Z5715,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z7169,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3683⟩,⟨⟨(R Z1048 u22 22),(R Z5015 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2147,Z6078,Z2147,Z2147⟩,⟨(R Z2988 u62 62),(R Z7587 u94 94),(R Z2988 u62 62),(R Z2988 u62 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1218 88),(R (R Z5077 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2225,Z6315,Z2225,Z2225⟩,⟨(R u127 Z3061 127),(R Z7722 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z291,(R (R Z4300 u22 22) u86 86),Z291,Z291⟩,⟨(R u28 Z1400 28),(R (R Z5331 u22 22) u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2363,(R Z6783 u68 68),Z2363,Z2363⟩,(R u63 Z3269 63)⟩,⟨⟨Z512,Z4640,Z512,Z512⟩,⟨Z1761,Z5510,Z1761,Z1761⟩,⟨(R u49 Z2550 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1958,Z5757,Z1958,Z1958⟩,⟨(R u63 Z2820 63),(R Z7263 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1274,Z5123,Z1274,Z1274⟩,⟨Z2250,Z6551,Z2250,Z2250⟩,⟨(R Z3120 u92 92),Z7759,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z340 79),Z4384,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,(R (R Z5353 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2396 u106 106),(R Z6855 u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3320⟩,⟨⟨(R u28 Z585 28),Z4712,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1812,(R Z5552 u106 106),Z1812,Z1812⟩,⟨(R u116 Z2678 116),(R Z7058 u83 83),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3613⟩,⟨⟨(R u15 Z765 15),(R Z4971 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),Z5829,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7325 u40 40) u83 83) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4150,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1297,Z5153,Z1297,Z1297⟩,⟨Z2273,(R (R Z6639 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u126 Z3215 126),(R (R Z7801 u40 40) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u1 Z424 1),Z4456,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5373 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2493,(R (R Z6894 u40 40) u104 104),Z2493,Z2493⟩,Z3380⟩,⟨⟨Z669,(R (R Z4788 u22 22) u86 86),Z669,Z669⟩,⟨(R u116 Z1858 116),Z5621,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2700,(R (R Z7145 u40 40) u104 104),Z2700,Z2700⟩,Z3647⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5000 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2134 u106 106),(R Z5998 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4268 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5185,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2329,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3244 63),Z7835,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z472,Z4568,Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6990 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3462⟩,⟨⟨(R Z718 u94 94),(R Z4884 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨(R (R Z2775 u22 22) u62 62),(R Z7192 u82 82),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,Z3697⟩,⟨⟨(R Z1071 u86 86),(R Z5027 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2151,(R Z6128 u94 94),Z2151,Z2151⟩,⟨(R u126 Z2992 126),(R (R Z7614 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,(R (R Z5039 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R Z3015 u106 106),(R Z7695 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z265,(R (R Z4278 u22 22) u86 86),Z265,Z265⟩,⟨(R u28 Z1350 28),(R (R Z5316 u22 22) u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2345,(R (R Z6749 u68 68) u82 82),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7848,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z483,Z4592,Z483,Z483⟩,⟨Z1726,(R (R Z5406 u22 22) u86 86),Z1726,Z1726⟩,⟨(R u113 Z2533 113),Z6996,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3489⟩,⟨⟨(R Z723 u94 94),(R Z4910 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1931,(R Z5736 u106 106),Z1931,Z1931⟩,⟨(R u126 Z2781 126),(R Z7226 u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2238,Z6415,Z2238,Z2238⟩,⟨(R u28 Z3075 28),Z7744,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R Z298 u86 86),Z4316,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u28 Z1410 28),(R (R Z5336 u22 22) u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2373 u62 62),(R (R Z6834 u68 68) u94 94),(R Z2373 u62 62),(R Z2373 u62 62)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z551 79),(R Z4664 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,Z5519,Z1786,Z1786⟩,⟨(R u113 Z2572 113),Z7027,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3542⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1969,Z5775,Z1969,Z1969⟩,⟨(R u127 Z2840 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1286,Z5139,Z1286,Z1286⟩,⟨Z2255,(R (R Z6575 u40 40) u104 104),Z2255,Z2255⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7768,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z353,Z4404,Z353,Z353⟩,⟨(R Z1495 u94 94),(R (R Z5360 u22 22) u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6861 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3335⟩,⟨⟨(R u15 Z630 15),(R Z4737 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z7100 u40 40) u104 104),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,Z3619⟩,⟨⟨(R u79 Z787 79),(R Z4977 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,(R Z5844 u106 106),Z2084,Z2084⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7361 u83 83),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1302 28),Z5163,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6670,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 (R Z3226 u94 94) 126),(R (R Z7818 u40 40) u104 104),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4480,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5380 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2505 u104 104),(R Z6915 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3399⟩,⟨⟨Z691,(R (R Z4796 u22 22) u86 86),Z691,Z691⟩,⟨Z1893,Z5650,Z1893,Z1893⟩,⟨(R u113 Z2731 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3663⟩,⟨⟨(R Z938 u20 20),(R Z5006 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2140,(R Z6014 u68 68),Z2140,Z2140⟩,⟨(R u113 Z2955 113),(R (R Z7469 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3986 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),(R Z5051 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2211,(R (R Z6192 u82 82) u94 94),Z2211,Z2211⟩,⟨(R u63 Z3037 63),(R Z7710 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5323 u22 22) u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2350,(R (R Z6758 u68 68) u82 82),Z2350,Z2350⟩,(R u127 Z3256 127)⟩,⟨⟨Z502,Z4608,Z502,Z502⟩,⟨Z1734,(R (R Z5415 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2537 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩,⟨⟨(R u15 Z732 15),(R Z4919 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,Z5744,Z1941,Z1941⟩,⟨(R u126 Z2796 126),(R Z7249 u82 82),(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1257,(R (R Z5086 u22 22) u86 86),Z1257,Z1257⟩,⟨Z2243,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2243,Z2243⟩,⟨(R u116 Z3099 116),(R (R Z7750 u40 40) u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4336,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5342 u22 22) u86 86),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u126 Z2382 126),(R Z6842 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R Z562 u76 76),Z4676,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1791,(R Z5535 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2609 49),Z7036,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3557⟩,⟨⟨Z758,(R Z4955 u76 76),Z758,Z758⟩,⟨(R Z1973 u104 104),Z5792,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7282 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4116 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1290 28),Z5143,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2259,Z6614,Z2259,Z2259⟩,⟨(R u127 Z3164 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4428,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1501,(R (R Z5365 u22 22) u86 86),Z1501,Z1501⟩,⟨Z2454,(R (R (R Z6867 u40 40) u68 68) u104 104),Z2454,Z2454⟩,Z3355⟩,⟨⟨(R u79 Z647 79),(R Z4747 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1833,(R Z5601 u106 106),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z7127 u94 94),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3635⟩,⟨⟨(R u79 Z794 79),(R Z4983 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2108,Z5869,Z2108,Z2108⟩,⟨Z2912,(R (R (R Z7378 u40 40) u83 83) u104 104),Z2912,Z2912⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1306,Z5170,Z1306,Z1306⟩,⟨Z2295,(R Z6723 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4500,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z5385 u22 22) u86 86),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2514 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3432⟩,⟨⟨Z702,Z4822,Z702,Z702⟩,⟨Z1899,Z5702,Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z7162,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩,⟨⟨Z1038,(R Z5010 u76 76),Z1038,Z1038⟩,⟨Z2144,(R (R Z6073 u40 40) u104 104),Z2144,Z2144⟩,⟨Z2981,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2981,Z2981⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5074 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2218,Z2218⟩,⟨(R u127 Z3051 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z284,(R (R Z4294 u22 22) u86 86),Z284,Z284⟩,⟨(R u28 Z1395 28),(R (R Z5328 u22 22) u86 86),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2357,(R (R Z6769 u68 68) u83 83),Z2357,Z2357⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4628,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u49 Z2547 49),Z7014,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1955,(R Z5754 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2811 63),(R Z7255 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4076 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1264,Z5111,Z1264,Z1264⟩,⟨Z2247,(R (R Z6542 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3109,Z7755,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z331 79),Z4352,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1454,(R (R Z5349 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2389,(R Z6847 u68 68),Z2389,Z2389⟩,(R u127 Z3300 127)⟩,⟨⟨Z580,Z4696,Z580,Z580⟩,⟨Z1799,Z5542,Z1799,Z1799⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7047 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3589⟩,⟨⟨(R u15 Z762 15),(R Z4968 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),Z5807,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R Z7297 u83 83),Z2859,Z2859⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4136,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1294,Z5148,Z1294,Z1294⟩,⟨Z2263,(R (R Z6635 u40 40) u104 104),Z2263,Z2263⟩,⟨(R u126 Z3209 126),(R (R Z7797 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z406,(R Z4444 u106 106),Z406,Z406⟩,⟨(R (R Z1522 u22 22) u62 62),(R (R Z5369 u22 22) u86 86),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R Z2478 u40 40),(R Z6876 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3375⟩,⟨⟨(R u79 Z658 79),(R (R Z4784 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1846,Z5605,Z1846,Z1846⟩,⟨(R u116 (R u84 Z2692 84) 116),Z7133,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4991 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),(R Z5979 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2930 49),(R Z7387 u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4262 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z5178,(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2326,(R (R Z6731 u68 68) u82 82),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R (R Z7829 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z463,Z4556,Z463,Z463⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5394 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6984 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨Z710,Z4874,Z710,Z710⟩,⟨Z1918,Z5722,Z1918,Z1918⟩,⟨Z2750,(R (R (R Z7177 u82 82) u83 83) u94 94),Z2750,Z2750⟩,Z3684⟩,⟨⟨Z1064,(R Z5017 u76 76),Z1064,Z1064⟩,⟨Z2148,(R Z6104 u82 82),Z2148,Z2148⟩,⟨Z2989,(R (R Z7590 u40 40) u104 104),Z2989,Z2989⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5078 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2230,(R (R Z6322 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3062 127),(R Z7723 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4302 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u28 Z1401 28),(R (R Z5332 u22 22) u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2366,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2366,Z2366⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z518 15),Z4644,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1762 u106 106),Z5511,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2551 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1959,Z5758,Z1959,Z1959⟩,⟨(R u63 Z2824 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4088 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1277,Z5124,Z1277,Z1277⟩,⟨Z2251,Z6554,Z2251,Z2251⟩,⟨Z3124,Z7761,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),Z4388,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1467,(R (R Z5354 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3324⟩,⟨⟨Z587,Z4716,Z587,Z587⟩,⟨Z1813,Z5555,Z1813,Z1813⟩,⟨(R u116 Z2679 116),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3614⟩,⟨⟨(R u15 Z766 15),(R (R Z4972 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2025 u104 104),Z5832,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R (R Z7346 u40 40) u83 83) u94 94) u104 104),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,Z3764⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4152,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1298,(R Z5158 u106 106),Z1298,Z1298⟩,⟨Z2274,(R (R Z6646 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u126 Z3217 126),(R (R Z7802 u40 40) u104 104),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4460,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u104 104),Z6896,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3392⟩,⟨⟨Z671,(R (R Z4789 u22 22) u86 86),Z671,Z671⟩,⟨(R (R Z1866 u68 68) u104 104),Z5630,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2706 49),Z7146,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z5002 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2135,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4270 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z5187,Z1341,Z1341⟩,⟨Z2330,(R Z6742 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z7836,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z474,Z4572,Z474,Z474⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6991 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3464⟩,⟨⟨Z719,(R (R (R Z4905 u22 22) u76 76) u86 86),Z719,Z719⟩,⟨Z1923,(R Z5732 u106 106),Z1923,Z1923⟩,⟨(R Z2776 u22 22),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3699⟩,⟨⟨(R Z1072 u86 86),(R Z5034 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2152,Z6130,Z2152,Z2152⟩,⟨(R u126 Z2998 126),(R (R Z7616 u40 40) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25169 ok25169)
