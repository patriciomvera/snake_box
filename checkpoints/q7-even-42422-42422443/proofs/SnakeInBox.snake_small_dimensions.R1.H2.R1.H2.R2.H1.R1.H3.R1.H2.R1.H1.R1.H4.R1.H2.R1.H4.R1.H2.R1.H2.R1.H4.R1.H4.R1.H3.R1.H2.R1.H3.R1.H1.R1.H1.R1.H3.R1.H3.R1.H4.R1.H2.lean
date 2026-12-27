import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s33765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 7748515307749944885286) (lf 57349)) (node (lf 31338833158153) (lf 837755296490422296) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 120959097602060) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 846766893925957644) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605869320014209030) (lf 10939072536) (lf 9003074055346641010738) (lf 79791760605869320014209030)) (node (lf 8929061900174174208146) (lf 810733698323644444) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434573) (lf 1062954526829281322) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566517) (lf 120952453726220) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626131) (lf 95668450885678) (lf 8707836088069808390212) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 138546787123240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1062972122102333528) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 8707709960891962720276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 927853686511222860) (lf 270351) (lf 270351)) (node (lf 138551150149788) (lf 1080976068271767616) (lf 138551150149788) (lf 138551150149788)) (node (lf 942183) (lf 9002812823478508863496) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 7969822192339821985828) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3408225) (lf 9002812842170206535722) (lf 1597579)) (node (lf 4093992997) (lf 138546786926616) (lf 4093992997) (lf 4093992997)) (node (lf 8634058123378647646346) (lf 1004413777510744084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127590605) (lf 1062940778772611084) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624369291) (lf 113262784528408) (lf 9002893914660080746552) (lf 13624369291)) (node (lf 31339638464533) (lf 837755296893321244) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 1004410481391730744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577880279) (lf 7453223277486374420500) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 98966985769012) (lf 972892974139195472) (lf 14429905047)) (node (lf 12416630964) (lf 7527172397661583638574) (lf 12416630964) (lf 12416630964)) (node (lf 138003542139083) (lf 972852292208394248) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872510601273245884) (lf 945837291111841812) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 8855419050058031251528) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 8707709954294892953608) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 7748515306650433257508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 8707746001783609655338) (lf 11074084997)) (node (lf 11142328850567594819598) (lf 1080963973643681816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625501773) (lf 1004406082002976804) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943823) (lf 909828284765110284) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 981874339434151964) (lf 9002983986652628320312) (lf 13892722831)) (node (lf 134702322573477) (lf 7600977378459460927516) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241804309) (lf 1004411581708681284) (lf 6241804309) (lf 6241804309)) (node (lf 2105561) (lf 9002758786880050085908) (lf 2105561) (lf 2105561))) (node (node (lf 3959644179) (lf 1080971125167358006) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 9298059832039456702516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 8707529810309797806088) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 6936723459416915230756) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 819734300642836496) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 860288693024784392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 9002920909869565952008) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 990882084149657636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 8707691962986127622194) (lf 13355835527)) (node (lf 1466419) (lf 927851479636181016) (lf 1466419) (lf 1466419)) (node (lf 129757137707210) (lf 860290894061338662) (lf 129757137707210) (lf 129757137707210)) (node (lf 2105585) (lf 107757508788236) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 112161125400616) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1080962874132037672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617969311018801217558) (lf 1004418179181199434) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846119099) (lf 6936804515414115024916) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 117660831105088) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575901) (lf 8855364996966898057270) (lf 4362575901) (lf 4362575901)) (node (lf 138553297944780) (lf 7969741112153366380552) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227907) (lf 7969759141945038684196) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 927820693310537744) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 105015306240012) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892553) (lf 801722100888010764) (lf 1892553) (lf 1892553)) (node (lf 3522881) (lf 7969759143044550311974) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 9002893904764476096550) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1080949679992307736) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 134153237331980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501035) (lf 90165322481676) (lf 8389501035) (lf 8389501035))) (node (node (lf 79174032212100) (lf 98966985670680) (lf 7748479288848530505784) (lf 79174032212100)) (node (lf 31339638579237) (lf 927827290380107804) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 1004410480989077554) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664576181) (lf 990910671452045324) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966516703378) (lf 918829992434565166) (lf 9003074065242245660740) (lf 98966516703378)) (node (lf 31339772813337) (lf 1080973869248479272) (lf 31339772813337) (lf 31339772813337)) (node (lf 729113) (lf 1099000919389798492) (lf 729113) (lf 729113)) (node (lf 141304224653533) (lf 882786896194338836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551816850932691550222) (lf 963883580894396494) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 516143) (lf 1080983764853276736) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 7453313342881852227592) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 7231970443788607258660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7969822195638356869162) (lf 1089541)) (node (lf 7315365931) (lf 98960341893144) (lf 7315365931) (lf 7315365931)) (node (lf 51132727140427) (lf 972882532805312532) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399416012) (lf 891806189405683724) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1946296333) (lf 131954482479128) (lf 9002902921859335503928) (lf 1946296333)) (node (lf 64325524299813) (lf 8855274910680699322396) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605092909203) (lf 972882535221231672) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 8117306064141126238228) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 927848737702264884) (lf 1062968266563715152) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 7896026217641687826484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 6051198663690790535176) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889000144529899582) (lf 1098959680724140052) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1318945) (lf 810727101253746704) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 882780299124572168) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 9002893903664964468772) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 990885382684540970) (lf 13221798021)) (node (lf 11745419407) (lf 918836583665713176) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 1004413778584485924) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 1062950674377408524) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 882808886426894396) (lf 13892968591)) (node (lf 134702859493557) (lf 9298077833243826683932) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241853509) (lf 1004421477313478724) (lf 6241853509) (lf 6241853509)) (node (lf 2056315) (lf 7231889370199221420052) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 918836589504331834) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 8855355988668131672116) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 6936714436824497684488) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 7969741127546529169444) (lf 8658067569) (lf 8658067569))) (node (node (lf 1351843) (lf 927820693310341136) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 1004418174752014344) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 1062924286098538504) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 8117513238520078680100) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 878300893047848976) (lf 7969876243231931924530) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 1135017065582231576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139655) (lf 1004421475300212774) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 1062957271447273484) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 117660831105064) (lf 7969903274725300846660) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 918834384642424872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 122609640030288) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 828743700665794580) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 131954482479168) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107765) (lf 927843783054721082) (lf 8389107765) (lf 8389107765)) (node (lf 1827035) (lf 6789167505832317108232) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 6789203550022498926628) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553314) (lf 7896107262643771342864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852041) (lf 107764957872140) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974473) (lf 891794094777597964) (lf 1974473) (lf 1974473)) (node (lf 3260741) (lf 7231952430489609371686) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1062940778772955174) (lf 1335429)) (node (lf 102816082649227) (lf 102258474024984) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509478091) (lf 1004393986301149204) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194637) (lf 1062939679260966924) (lf 7584194637) (lf 7584194637))) (node (node (lf 109960827576454) (lf 102265520603160) (lf 9002857885863061717048) (lf 109960827576454)) (node (lf 33538661834773) (lf 6862999529118679597084) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 1004418177570586674) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 1098999263142838284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 963877534318641198) (lf 8117540278809540624454) (lf 1237015)) (node (lf 35737953542185) (lf 1135019264605519912) (lf 35737953542185) (lf 35737953542185)) (node (lf 1794139) (lf 747672307484426248) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 8707745989688981749780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564833) (lf 1080977171206242382) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 8043699260418551283784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 8117396129536604045320) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 7748479277853414228004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 7231970447087142141994) (lf 4630585349)) (node (lf 7315169293) (lf 963869282075574296) (lf 7315169293) (lf 7315169293)) (node (lf 59928551710789) (lf 1098983322371915796) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 972870983906312204) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 783715955829489692) (lf 9002920936257845018680) (lf 81000833945388945089052676)) (node (lf 103916265447603) (lf 927827290380304412) (lf 103916265447603) (lf 103916265447603)) (node (lf 1089990970752647314) (lf 1099000916973879352) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023641) (lf 6936723450620822208532) (lf 2023641) (lf 2023641))) (node (node (lf 84626873552489231146975240) (lf 837769597188259894) (lf 1099008059235991632) (lf 84626873552489231146975240)) (node (lf 103916399583387) (lf 918833285130879028) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 6936642379230459625480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 8117540251321749930004) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 927820693310210064) (lf 2214797329) (lf 2214797329)) (node (lf 1026932878649893058) (lf 9298140915524447191126) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 9002902910864219226148) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 8707836073776157229098) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 109955995140120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 1004421475165995044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792662171728) (lf 103359462211596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10035389081661512728584) (lf 100066497314856) (lf 1062952873400860732) (lf 10035389081661512728584)) (node (lf 103915996881045) (lf 918829986595848232) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973254165) (lf 1099000917779185732) (lf 5973254165) (lf 5973254165)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 918834384642506806) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 7969732104954111623176) (lf 8389369933) (lf 8389369933)) (node (lf 8657969217) (lf 6567806592340562624548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1351717) (lf 6715425569931664982032) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1099000913752653832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892519) (lf 8117540244724680163336) (lf 1892519) (lf 1892519)) (node (lf 3391803) (lf 8707836070477622345764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666230281) (lf 900827137522073616) (lf 9002902918560800620594) (lf 22541666230281)) (node (lf 133602945179827) (lf 1080976068271767576) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717255) (lf 1099000915765919782) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1062958370958917644) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 131954482479144) (lf 972885277557784644) (lf 14161436819)) (node (lf 101717107859607) (lf 102258876825640) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 972892981051457618) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 8707691946493453205524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719763613) (lf 927851485340483656) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 9298059835337991585850) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657772625) (lf 765686708812726280) (lf 8657772625) (lf 8657772625)) (node (lf 3293449) (lf 8707664933691781955620) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 7600977371862391160848) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 111063492804620) (lf 14564270279) (lf 14564270279)) (node (lf 7181262891) (lf 972858889278226444) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 8117396146029278461990) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 8707836071577133973542) (lf 1335431)) (node (lf 1053944579064422562) (lf 113254932480024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 860290892853379092) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639757) (lf 846767993437601804) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033517067) (lf 109962102112280) (lf 7748515317645549535288) (lf 5033517067)) (node (lf 64324987412501) (lf 8855247889082935050268) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 1062972119552196658) (lf 7583965257) (lf 7583965257)) (node (lf 2023667) (lf 6567779561946705330196) (lf 2023667) (lf 2023667))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 1062960569982255178) (lf 12282159251)) (node (lf 11511056563710617616424) (lf 981902372551442472) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12765696388745191309338) (lf 882780298318807048) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445872513900345131196) (lf 9002902902068126203924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 1080981571400237142) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 8043708267617806041160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 7305757404690416893960) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 9002857874867945439268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 8707709972986590625834) (lf 2483200005)) (node (lf 1351139265865875468) (lf 100059853537304) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 59928551710733) (lf 860280998322323492) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194347) (lf 97861903990796) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 918823944650850332) (lf 1098979471933440056) (lf 5301985295)) (node (lf 103915996995749) (lf 7600959364060951412764) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852466259) (lf 972882535489667132) (lf 7852466259) (lf 7852466259)) (node (lf 17248985273) (lf 7748380189865518874644) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269787) (lf 900827140072210486) (lf 9003002015344788996178) (lf 1269787)) (node (lf 138001260109995) (lf 7527172400960118521908) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 666607517010395144) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 9003074038853966594068) (lf 2056415) (lf 2056415))) (node (node (lf 270353) (lf 7600761199080276983824) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1004384089891045384) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 8117459179931387346952) (lf 1876165) (lf 1876165)) (node (lf 3162419) (lf 8117477209723059650596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 9003074050948594499626) (lf 10134560903)) (node (lf 16107552912) (lf 119852807749656) (lf 16107552912) (lf 16107552912)) (node (lf 130306960629957) (lf 1099000915631702052) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194349) (lf 1062952873400696844) (lf 16175194349) (lf 16175194349))) (node (node (lf 87970662170760) (lf 10939269160) (lf 9002983988851651575868) (lf 87970662170760)) (node (lf 6936804533563976614036) (lf 918833285130780712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852498965) (lf 1004423676470984774) (lf 7852498965) (lf 7852498965)) (node (lf 16846315739) (lf 7748434233061047418900) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 112163272884288) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 7527172402059630149686) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 6272640657369000624136) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105585) (lf 7305676355290286866468) (lf 2105585) (lf 2105585))) (node (node (lf 125356406513826) (lf 7600869285471334072336) (lf 125356406513826) (lf 125356406513826)) (node (lf 48933166964805) (lf 122606552645644) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 9003074032256896827400) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9003074047650059616292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 981891930814890000) (lf 9002956961756329164850) (lf 79790579942186610048679940)) (node (lf 133602945163411) (lf 1080981565829988376) (lf 133602945163411) (lf 133602945163411)) (node (lf 1071978770998018190) (lf 1004410480452206634) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 990902974870536204) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 878300895061114926) (lf 7969939303522319876164) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 112155286831144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1099000918718709842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 7453331363877431509012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990895282853224602) (lf 981894683016511560) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138551150198964) (lf 963880277192015936) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585337443753263136) (lf 9002776794681489833992) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3244301) (lf 7305739405685070168100) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981061849222) (lf 9298077826646756917264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 115461539381260) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 747687700647411724) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 7969840207837843128358) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 7969876236634862157862) (lf 155653)) (node (lf 1333096278779019300) (lf 85766202163224) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 50033081294923) (lf 122610311200780) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 882795691481792524) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605869320014209028) (lf 13086556184) (lf 7231970454783723536440) (lf 79791760605869320014209028)) (node (lf 8929061901273685835922) (lf 837755296490520604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523155985) (lf 1099000916034355242) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936101522781798452) (lf 129749620490252) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339626117) (lf 107214061174830) (lf 9002983993249698086980) (lf 99516339626117)) (node (lf 1515577) (lf 918844280247222312) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 1098997069152944216) (lf 5973401625) (lf 5973401625)) (node (lf 139105067049149) (lf 9002857866071852417044) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 981896882039767116) (lf 221207) (lf 221207)) (node (lf 532543) (lf 1135019264605519936) (lf 532543) (lf 532543)) (node (lf 843811) (lf 6936804508817045258248) (lf 843811) (lf 843811)) (node (lf 3375385) (lf 8117396144929766834212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3440993) (lf 6936804527508742930474) (lf 1335443)) (node (lf 2885984269) (lf 900815587817930776) (lf 2885984269) (lf 2885984269)) (node (lf 8634058124478159274122) (lf 81369229680660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167116) (lf 828755793682972684) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 117658683621400) (lf 891813886658396216) (lf 13624500363)) (node (lf 64325255864357) (lf 7379535384781250838556) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1004411580903374904) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 738671708118220820) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 107214463828020) (lf 990907372917112912) (lf 963870385950048390)) (node (lf 1531963) (lf 6863008549512073887796) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 990866690986311688) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 972858889278717972) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 9298239987019668127816) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9002857859474782650376) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 7969876235535350530084) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 9002893906963499352106) (lf 13221568645)) (node (lf 11745452199) (lf 1135007169977434136) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140365) (lf 882810541331480612) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 101160438923276) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 8707854095871248138296) (lf 11745222795)) (node (lf 134702322573461) (lf 7896125283639350624284) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852417093) (lf 1004413780731969604) (lf 7852417093) (lf 7852417093)) (node (lf 2105529) (lf 6567806583544469602324) (lf 2105529) (lf 2105529))) (node (node (lf 6107389979) (lf 102265520652346) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 7600977391653600460852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 9002677715489687502856) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 7231871364596804927524) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 79169132494864) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 1004403881100640264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 945830694042075144) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 1062939679261327396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 89619861667856) (lf 9002839868166017318962) (lf 11208417415)) (node (lf 32439284441139) (lf 963880277192015896) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062970472097464516) (lf 882810541465698342) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1990771) (lf 945863679390810124) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 113260637044776) (lf 8707755023276515573828) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1135006070465789992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 1004421477716131914) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9298289549712696230074) (lf 7231952420594004721684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 119857706909760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389140541) (lf 8855401025763917086774) (lf 8389140541) (lf 8389140541)) (node (lf 121510666272924) (lf 8117315064743311228936) (lf 121510666272924) (lf 121510666272924)) (node (lf 3285391) (lf 8117333094534983532580) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1080943082922835984) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 105015708942348) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974501) (lf 828743699054886924) (lf 1974501) (lf 1974501)) (node (lf 3547567) (lf 8707628905994274553894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 891803991053746214) (lf 1106053)) (node (lf 3959808043) (lf 1134992876326060056) (lf 3959808043) (lf 3959808043)) (node (lf 99740291233316286277107722) (lf 134155384815628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194661) (lf 945846087204503564) (lf 7584194661) (lf 7584194661))) (node (node (lf 900799099506311300) (lf 107214463729688) (lf 7969840217733447778360) (lf 900799099506311300)) (node (lf 31339638579221) (lf 1080949679992406044) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965263) (lf 1004411580500721714) (lf 7583965263) (lf 7583965263)) (node (lf 16980549861) (lf 1062968266563715084) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966046916740) (lf 927837191689322542) (lf 972886377069412422) (lf 98966046916740)) (node (lf 35737953558569) (lf 927853678659469352) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 1099008066416705644) (lf 5973286937) (lf 5973286937)) (node (lf 141304224653501) (lf 7748515297854340235284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 963883583041880142) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 1135039055815114816) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 828737103596027912) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 7305757420083579682852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3539297) (lf 8117396148228301717546) (lf 872488965)) (node (lf 7315218445) (lf 900818886352863256) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162635) (lf 1004421474092253204) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135037413930598604) (lf 909820588183601164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42333143965709) (lf 138551552344088) (lf 909828285167910968) (lf 42333143965709)) (node (lf 64325524299797) (lf 9297996768450533867548) (lf 64325524299797) (lf 64325524299797)) (node (lf 1089990970954113218) (lf 1004421476508172344) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023669) (lf 8707601874500905631764) (lf 2023669) (lf 2023669))) (node (node (lf 48932092846101) (lf 1080962877555081268) (lf 1098997064119550032) (lf 48932092846101)) (node (lf 103916399648939) (lf 837768491032854580) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 6124985639985762959368) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 7969939277134040809492) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 79169132363792) (lf 2214830097) (lf 2214830097)) (node (lf 5167980613) (lf 9298122896727891165262) (lf 5167980613) (lf 5167980613)) (node (lf 7315693637) (lf 7748515291257270468616) (lf 7315693637) (lf 7315693637)) (node (lf 3457321) (lf 891802891542118436) (lf 3457321) (lf 3457321)))) (node (node (node (lf 882795696851320965) (lf 3219847) (lf 1062942977796210730) (lf 882795696851320965)) (node (lf 16040452263) (lf 963872580610506776) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 122606553006116) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 1098979471933243404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 107214061027368) (lf 7969876248729490063420) (lf 1187857)) (node (lf 101716973625493) (lf 8043708243428550230044) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852499033) (lf 1004423676336767044) (lf 7852499033) (lf 7852499033)) (node (lf 8389615707) (lf 765693305882492948) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 9298077846437966217268) (lf 35738222026805) (lf 35738222026805)) (node (lf 761933) (lf 7231862342004387381256) (lf 761933) (lf 761933)) (node (lf 1056893) (lf 8117315080136474017828) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 963849490866176016) (lf 1368227) (lf 1368227)) (node (lf 8486466157489772093634) (lf 1004421473286946824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958119) (lf 1098953083654373384) (lf 1958119) (lf 1958119)) (node (lf 3309881) (lf 8707809048879858073636) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 8117450195821876772914) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 927853678659469336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556295) (lf 1004423674323501094) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 1098986069003108364) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 119857706909736) (lf 8117477227315245695044) (lf 14161207443)) (node (lf 101717107957927) (lf 927841584031383592) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 122610042732624) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 7748461254658811691028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730843) (lf 138549404860480) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 1080966172667019322) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 6936741458422261956616) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 6936777502612443775012) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 8043681215233716191248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 122608700391436) (lf 119310502125765) (lf 119310502125765)) (node (lf 131956832239816) (lf 909808493555515404) (lf 131956832239816) (lf 131956832239816)) (node (lf 3293509) (lf 828753596270444582) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1098969576328790054) (lf 1597573)) (node (lf 129205167055019) (lf 4295295000) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 1004396185324437524) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389501005) (lf 1098968476816801804) (lf 8389501005) (lf 8389501005))) (node (node (lf 109960827576452) (lf 107214866432024) (lf 7305793459875714990136) (lf 109960827576452)) (node (lf 64325524299827) (lf 810733699129049116) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843418185) (lf 972882534818578482) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135041812513980596) (lf 1099008059235991564) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3691192343) (lf 981880387217866798) (lf 8707836089169320017990) (lf 3691192343)) (node (lf 35737953542169) (lf 981897974504865832) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398278219) (lf 765686706262343688) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 9002893894868871446548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1080977173353726030) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 8855355999663247949896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 8707691939896383438856) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 7969840206738331500580) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 846770193803214890) (lf 1409392645)) (node (lf 7315365901) (lf 981883680853491736) (lf 7315365901) (lf 7315365901)) (node (lf 42336231399437) (lf 1099000914557960212) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 990885382684229644) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 837759151358033948) (lf 972878680488017976) (lf 1171471)) (node (lf 101716973740197) (lf 1080949679992602652) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929206034056095482002) (lf 1004410481660166204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023609) (lf 7231871355800711905300) (lf 2023609) (lf 2023609))) (node (node (lf 84628054144109948558278664) (lf 100066497396790) (lf 8117540285406610391122) (lf 84628054144109948558278664)) (node (lf 138001394393259) (lf 963869282075672628) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 7231790284410349322248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 8707836061681529323540) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1080943082922508304) (lf 4362346521) (lf 4362346521)) (node (lf 8412634141899923931268) (lf 9298239996915272777818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 909817290051633188) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 9002983978956046925866) (lf 4764803079)) (node (lf 16174669969) (lf 112155286831128) (lf 16174669969) (lf 16174669969)) (node (lf 121509793849541) (lf 1004423674189283364) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323242064) (lf 945859281344233484) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512712200) (lf 107214597963816) (lf 1098981670956695612) (lf 10035389081661512712200)) (node (lf 134702859460773) (lf 819754091852234792) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852466197) (lf 122608834707526) (lf 7852466197) (lf 7852466197)) (node (lf 16980599019) (lf 6789203541226405904404) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 109962102112320) (lf 14698111115) (lf 14698111115)) (node (lf 4094124085) (lf 927841584031465526) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 8117306057544056471560) (lf 6241755165) (lf 6241755165)) (node (lf 1056833) (lf 6789167521225479897124) (lf 1056833) (lf 1056833))) (node (node (lf 3557105701) (lf 810727102059282448) (lf 3557105701) (lf 3557105701)) (node (lf 8486466157489704943750) (lf 105013292728332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 8707836055084459556872) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 9002983975657512042532) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 918823943845543952) (lf 9002920932959310135346) (lf 40133852274697)) (node (lf 133603213615283) (lf 1135019264605519896) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998051014) (lf 1004400584847409194) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 111056043720716) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 138549404860456) (lf 990899676335702084) (lf 1220629)) (node (lf 135802102669479) (lf 927843783054671912) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1004421478253002834) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 927851487487967304) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 9298077849736501100602) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337443753328720) (lf 7969759126551875895304) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3326217) (lf 9002812838871671652388) (lf 3326217) (lf 3326217))) (node (node (lf 819750800901554310) (lf 7896125277042280857616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 122609103093772) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 990873288056143884) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 8707691956389057855526) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 9002983976757023670310) (lf 1597575)) (node (lf 1053937981793255562) (lf 117653515862040) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478226456770) (lf 1004406080929234964) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091621) (lf 891803990382395404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 109964249595928) (lf 7969876246530466807864) (lf 11476787339)) (node (lf 33538930286629) (lf 9297969746852769595420) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436416017) (lf 1098983324385181746) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 6789140490831622602772) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 8117540281008563880010) (lf 14429642899)) (node (lf 11511025036863824265240) (lf 1135024762163740712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439179) (lf 891787497707765768) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 909808493958610964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 8855365006862502707272) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 846751502105542664) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 9002857878166480322602) (lf 4630683653)) (node (lf 1433647) (lf 900819985864507416) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 1004400584444756004) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 1098976173398310924) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 918841536836894748) (lf 8117513249515194957880) (lf 9731956875)) (node (lf 103915996995733) (lf 8043681221830785957916) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973368853) (lf 1004421476776607804) (lf 5973368853) (lf 5973368853)) (node (lf 2007257) (lf 7969741118750436147220) (lf 2007257) (lf 2007257))) (node (node (lf 1946378259) (lf 927841589735833654) (lf 9003074072938827055186) (lf 1946378259)) (node (lf 138001260109979) (lf 7600959377255090946100) (lf 138001260109979) (lf 138001260109979)) (node (lf 761947) (lf 7748299118475156291592) (lf 761947) (lf 761947)) (node (lf 2056383) (lf 6272640672762163413028) (lf 2056383) (lf 2056383))) (node (node (lf 532513) (lf 8043483056850111528976) (lf 532513) (lf 532513)) (node (lf 47834058006599) (lf 860277697908342792) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876133) (lf 8707754990291166740488) (lf 1876133) (lf 1876133)) (node (lf 3277107) (lf 8707773020082839044132) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 6936804531906789441586) (lf 11208302727)) (node (lf 16107552912) (lf 131948912050200) (lf 16107552912) (lf 16107552912)) (node (lf 1062970472097464516) (lf 860280998456541222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974511) (lf 1098981670956531724) (lf 1974511) (lf 1974511))) (node (node (lf 3422724115) (lf 13086752808) (lf 9003074060844199149628) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 927840484519739432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852302357) (lf 1062972120894373958) (lf 7852302357) (lf 7852302357)) (node (lf 16846315707) (lf 7969795161945964691476) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 113260637044800) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575925) (lf 7600959378354602573878) (lf 4362575925) (lf 4362575925)) (node (lf 121510733389981) (lf 6936723444023752441864) (lf 121510733389981) (lf 121510733389981)) (node (lf 3162371) (lf 7453250307880231714852) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 8855247882485865283600) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 105014500835340) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 738671705165299724) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 6789167522324991524902) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 1080971122617221136) (lf 8117540267814424346674) (lf 79791760533807327459983364)) (node (lf 6863008549520194945170) (lf 1135024762163740696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092016033906830) (lf 1004418177033715754) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 1062960569982205964) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946361877) (lf 819750800632234030) (lf 8117513256112264724548) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 113254932676648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 990910678095855704) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 846758099175309332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282651873428) (lf 1080973872671359048) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1135011022429913244) (lf 1080973869248479296) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1585337443484827680) (lf 801715505831755784) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3375377) (lf 7453313358275015016484) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174565) (lf 8855364976076177129488) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 122609640030220) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 765702099425329164) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 8707709970787567370278) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 8117450189224807006246) (lf 286725)) (node (lf 1333096278779019272) (lf 900805692213133336) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 58829174317131) (lf 129755190755340) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234301610) (lf 891802890870751244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499207) (lf 95668450738200) (lf 7305757431078695960632) (lf 110510650499207)) (node (lf 1482805) (lf 85766202261532) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 1004403883919212594) (lf 5436465225) (lf 5436465225)) (node (lf 16980549875) (lf 134148203872268) (lf 16980549875) (lf 16980549875))) (node (node (lf 810733704834072708) (lf 900815593925050414) (lf 8707854102468317904964) (lf 810733704834072708)) (node (lf 35737953558581) (lf 927851479636181032) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 1099000919121363032) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719085) (lf 7305793440084505690132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 1080976071694614604) (lf 221199) (lf 221199)) (node (lf 516155) (lf 981897974504865856) (lf 516155) (lf 516155)) (node (lf 942187) (lf 7231952413996934955016) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 8707691955289546227748) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3473761) (lf 7231952432688632627242) (lf 1597587)) (node (lf 7315218469) (lf 918829986595848216) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 122605479264276) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416036) (lf 846770192460890124) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 909820593553129611) (lf 117660831105048) (lf 7969885253729721565240) (lf 909820593553129611)) (node (lf 64325255864341) (lf 7527109337371195686940) (lf 64325255864341) (lf 64325255864341)) (node (lf 6107619411) (lf 105015709139000) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7748371182666264117268) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 900827139937992756) (lf 1098993765584617552) (lf 31337759301641)) (node (lf 33539064487979) (lf 819754092523339828) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 1062924286097981448) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056879) (lf 990873288056635412) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 702640708586242064) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 8855365009061525962828) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 7305793433487435923464) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 8117450188125295378468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 891806190077001770) (lf 11074183301)) (node (lf 11745452175) (lf 102258876825624) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 1004410480049553444) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 972878680487821324) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 1080971123422527516) (lf 9003002001051137835064) (lf 11745222791)) (node (lf 103916265447589) (lf 8043699236229295472668) (lf 103916265447589) (lf 103916265447589)) (node (lf 5570600981) (lf 122608700489796) (lf 5570600981) (lf 5570600981)) (node (lf 1777849) (lf 6789167512429386874900) (lf 1777849) (lf 1777849))) (node (node (lf 10537361555) (lf 107214866481210) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 7896125296833490157620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 6272631650169745866760) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 7305658340891777351716) (lf 1958079) (lf 1958079))) (node (node (lf 352291) (lf 900799095143464976) (lf 352291) (lf 352291)) (node (lf 118211393167559) (lf 1004410478170505224) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547813) (lf 972852292208951304) (lf 16443547813) (lf 16443547813)) (node (lf 3473719) (lf 1098968476817162276) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 107212047712272) (lf 9002857882564526833714) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 981894675969933336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 129757137707204) (lf 1004410480183771174) (lf 129757137707204) (lf 129757137707204)) (node (lf 7852679251) (lf 972885277557686284) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 113262784528424) (lf 9002902928456405270596) (lf 12013707411)) (node (lf 1499191) (lf 100059853537320) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1004423676739420234) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 7305739396888977145876) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 119859854393408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 900822184887844922) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944732) (lf 8707610875103090622472) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 7527172381168909221904) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 122607894986764) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175112393) (lf 846758097832804364) (lf 16175112393) (lf 16175112393)) (node (lf 3178821) (lf 9002812839971183280166) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 945847186716491814) (lf 1138821)) (node (lf 7181033515) (lf 98959536488472) (lf 7181033515) (lf 7181033515)) (node (lf 99740291233317385788735498) (lf 1004392886789505044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 972867685371379724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900799099506311300) (lf 100066497314840) (lf 8117414170323392626744) (lf 900799099506311300)) (node (lf 64325255864371) (lf 1134992876326158364) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 1004413779524010034) (lf 5436465169) (lf 5436465169)) (node (lf 16980549813) (lf 1098997064119549964) (lf 16980549813) (lf 16980549813))) (node (node (lf 810733704834072708) (lf 927848737299611694) (lf 1062958370958999622) (lf 810733704834072708)) (node (lf 35737953558553) (lf 981896874993221672) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384969) (lf 666607512983797768) (lf 14564384969) (lf 14564384969)) (node (lf 141304224522429) (lf 7969876226739257507860) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 981897979403911246) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 7600977402648716738632) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 7748461248061741924360) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7453331372673524531236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 8707691958588081111082) (lf 1409359877)) (node (lf 4093943821) (lf 918833285130780696) (lf 4093943821) (lf 4093943821)) (node (lf 44535388921869) (lf 1004423673115541524) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399366860) (lf 93463857414156) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5167521805) (lf 89620666974236) (lf 7969903268128231079992) (lf 5167521805)) (node (lf 64324987297813) (lf 900805692213428252) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380672499858) (lf 1004423675531460664) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896665) (lf 9002749779680795328532) (lf 16577896665) (lf 16577896665))) (node (node (lf 31338296188937) (lf 1080971125033140276) (lf 1062970465587003472) (lf 31338296188937)) (node (lf 103916399648923) (lf 9297996781644673400884) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 6272559592575707807752) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 900799095143333904) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 9298140911126400680014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 7969876220142187741192) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 7969885242734605287460) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1098971775352045610) (lf 1105927)) (node (lf 131403384971431) (lf 1080966172666970136) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625468941) (lf 1004418176631062564) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 882808885621522444) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 98966985670696) (lf 9002893916859104002108) (lf 44531361882121)) (node (lf 134702591025317) (lf 8855364982673246896156) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241853461) (lf 1062957277017636932) (lf 6241853461) (lf 6241853461)) (node (lf 8389615675) (lf 7969759133148945661972) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 963872585778118714) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 8855364995867386429492) (lf 4362575931) (lf 4362575931)) (node (lf 1024093) (lf 7305649318299359805448) (lf 1024093) (lf 1024093)) (node (lf 8658067521) (lf 8707610890496253411364) (lf 8658067521) (lf 8658067521))) (node (node (lf 1400995) (lf 1080943082922639376) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 1004423672310235144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023655) (lf 8117513223126915891208) (lf 2023655) (lf 2023655)) (node (lf 3326265) (lf 9002956954059747770404) (lf 3326265) (lf 3326265)))) (node (node (node (lf 22541666164743) (lf 107212047908880) (lf 9002893911361545863218) (lf 22541666164743)) (node (lf 102816619602099) (lf 963882476215304216) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322920481182758551566) (lf 1062954526560845862) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846332147) (lf 108857020432396) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 119859854393384) (lf 8707773037675025088580) (lf 12013756563)) (node (lf 101717107957911) (lf 1080963973643681832) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 129755190755408) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 7969822183543728963604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 138551552344128) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107741) (lf 1135009369000771642) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 7231889363602151653384) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 801730898994544676) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 8855337954478412857360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 108864469516300) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 81369229328396) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 7748461264554416341030) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 9002956955159259398182) (lf 1138823)) (node (lf 129204361715851) (lf 109955994943512) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410282221707) (lf 1004400583371014164) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091627) (lf 765703198936973324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 10939269144) (lf 7453367412465659838520) (lf 2885787659)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 1004421476105519154) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 981891932828155950) (lf 972888576092667978) (lf 5838675991)) (node (lf 31339638497305) (lf 1080977167783411752) (lf 31339638497305) (lf 31339638497305)) (node (lf 12765561280206010400794) (lf 828737101985054728) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139104127525053) (lf 891794095449096212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 9298077857433082495048) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8117414159328276348964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 7969840210036866383914) (lf 2483134469)) (node (lf 1351112876378849292) (lf 1080962874132037656) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 59929625469003) (lf 860278799299035172) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960527) (lf 1062942977795899404) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 89620667170844) (lf 990893079265935416) (lf 3154255887)) (node (lf 101716973740181) (lf 1134992876326354972) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241853523) (lf 1004411581171810364) (lf 6241853523) (lf 6241853523)) (node (lf 2105589) (lf 7453232284685629177876) (lf 2105589) (lf 2105589))) (node (node (lf 84628054252200188107210772) (lf 107214598045750) (lf 8707836095766389784658) (lf 84628054252200188107210772)) (node (lf 138001394393243) (lf 1080962874132135988) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 7305577260705321746440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 9002983966861419020308) (lf 2056439) (lf 2056439))) (node (node (lf 270361) (lf 1134986279256260624) (lf 270361) (lf 270361)) (node (lf 1026930679425286276) (lf 105012487356424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 891787498379329544) (lf 1941733) (lf 1941733)) (node (lf 3457327) (lf 7748542328248197529636) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 8707854088174666743850) (lf 4765048839)) (node (lf 1425552) (lf 113254932676632) (lf 1425552) (lf 1425552)) (node (lf 130305886871749) (lf 1062954526426628132) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200723024) (lf 972880879511109644) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731956873) (lf 102265520603176) (lf 9002956967253887303740) (lf 9731956873)) (node (lf 134702859460757) (lf 98960341893160) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852499013) (lf 1004418178912763974) (lf 7852499013) (lf 7852499013)) (node (lf 16980599003) (lf 6936777493816350752788) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 109964249595968) (lf 14698373275) (lf 14698373275)) (node (lf 4094124061) (lf 1080963973643763766) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 8707601867903835865096) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 6936741473815424745508) (lf 2105597) (lf 2105597))) (node (node (lf 88255274414891845003001860) (lf 7379508356586416799760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 122605478772748) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9002983960264349253640) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8707854084876131860516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 927831143100301328) (lf 972875381953134642) (lf 40134926016521)) (node (lf 102816619585683) (lf 963883575726948376) (lf 102816619585683) (lf 102816619585683)) (node (lf 999912930287337614) (lf 860290894329774122) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 945866977925742604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893651) (lf 138551552344104) (lf 1062957271447371844) (lf 1677893651)) (node (lf 100617327796375) (lf 1135009369000722472) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1004423677276291154) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 7231970434992514236436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 846764701413228692) (lf 963880282359513160) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139100905971869) (lf 918844280247222336) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585317652275527712) (lf 8117333079141820743688) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3178765) (lf 6936804524210208047140) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652258) (lf 8043699229632225706000) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512009) (lf 5369225228) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1062930883167813644) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 9002839861568947552294) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 9003001991155533185062) (lf 1204363)) (node (lf 1053944578863022218) (lf 119852807553048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 1004410478975811604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057823949) (lf 91264834125836) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 112161125400600) (lf 8117450199120411656248) (lf 13624270987)) (node (lf 33538930286613) (lf 6863008536317934354460) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843385361) (lf 1099000916571226162) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023639) (lf 6936714443421567451156) (lf 2023639) (lf 2023639))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 8707836091368343273546) (lf 12282159239)) (node (lf 11511056563710483300376) (lf 1135039055815114792) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 138003542139091) (lf 909801896485683208) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 8707773011286746021908) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 9298086864632337252424) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 7969840191345168711688) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 7453367401470543560740) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 882798990822244394) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 918834384642424856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 860288694903832612) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194319) (lf 846777889042399244) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 927831143905607708) (lf 9002956965054864048184) (lf 9731956871)) (node (lf 134702859460787) (lf 8855337961075482624028) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241804357) (lf 1004423675799896124) (lf 6241804357) (lf 6241804357)) (node (lf 2007225) (lf 8117315071340380995604) (lf 2007225) (lf 2007225))) (node (node (lf 3959660571) (lf 927848737836482614) (lf 9003002018643323879512) (lf 3959660571)) (node (lf 138001260044443) (lf 7896107282434980642868) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 7969660047360073564168) (lf 6241869901) (lf 6241869901)) (node (lf 2023663) (lf 6567788577942053109796) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 8855139796094808195088) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 1004392885984198664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 9002902895471056437256) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 945846087204864036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 107212047581200) (lf 828760193340211250) (lf 13355786375)) (node (lf 16107552912) (lf 138546787123224) (lf 16107552912) (lf 16107552912)) (node (lf 120960038027460) (lf 860285396503117862) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952557) (lf 891820483057057804) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 109962102112296) (lf 891820483728162884) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 963869282075574312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1099000917913403462) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 8707664924895688933396) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 113262784528448) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 7896107283534492270646) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 7231871349203642138632) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 765702101975515172) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 900799095143661584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 122606686879756) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974503) (lf 747678904554258444) (lf 1974503) (lf 1974503)) (node (lf 3473729) (lf 6936741474914936373286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605864921497911300) (lf 1135014318145765392) (lf 9002983983354093436978) (lf 79791760605864921497911300)) (node (lf 8929061901273753084066) (lf 1080983764853276696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523156041) (lf 972882534281707562) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 115454224498700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556974613) (lf 878301994572759086) (lf 9002956971651933814852) (lf 3556974613)) (node (lf 9076653869361651925142) (lf 117653516058664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729175) (lf 1004423677678944344) (lf 729175) (lf 729175)) (node (lf 139105067245757) (lf 7748479269057321205780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 990895282853224596) (lf 1080973874818842696) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 138551150198940) (lf 1135017065582231616) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 7969795155348894924808) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 828752496758816804) (lf 3457297) (lf 3457297))) (node (node (lf 22542605918217) (lf 9298086833846011674640) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 118760074313740) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 801730896981164044) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 9002857875967457067046) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 8707745999584586399782) (lf 90119)) (node (lf 1333096278779002888) (lf 918820090991050776) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 99739700883462732043010058) (lf 129757338238988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 909817289648668684) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 107214061027352) (lf 846777890384609336) (lf 110510650499205)) (node (lf 33538930286643) (lf 918820090991149084) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843434569) (lf 1004406082942500914) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662517) (lf 1098993765584617484) (lf 16443662517) (lf 16443662517))) (node (node (lf 85771907383428) (lf 900827139535339566) (lf 9003002007648207601732) (lf 85771907383428)) (node (lf 31339772813353) (lf 963880277192015912) (lf 31339772813353) (lf 31339772813353)) (node (lf 729161) (lf 1062972122370768988) (lf 729161) (lf 729161)) (node (lf 141304224719037) (lf 7453367392674450538516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 516111) (lf 1080976073842098252) (lf 516111) (lf 516111)) (node (lf 516151) (lf 1080977167783411776) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 7305739390291907379208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 9002839860469435924516) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 828755795293700138) (lf 7158066364012550996100)) (node (lf 4093992973) (lf 819754091852234776) (lf 4093992973) (lf 4093992973)) (node (lf 44535388921925) (lf 1004418175557320724) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218402152652) (lf 882798990016725004) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1946263563) (lf 131952334995480) (lf 8707755016679445807160) (lf 1946263563)) (node (lf 33538661720085) (lf 7600896313666168111132) (lf 33538661720085) (lf 33538661720085)) (node (lf 133605361377491) (lf 1004418177973239864) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 7969732111551181389844) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 927840490224205876) (lf 990910671452045392) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 7379517383576880857140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 1098953083653816328) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 1062930883168305172) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 79167521751056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 8855419052257054507084) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7453367386077380771848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 8707745998485074772004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8707755008982864412714) (lf 13221666949)) (node (lf 16040452267) (lf 900822184887795736) (lf 16040452267) (lf 16040452267)) (node (lf 59929625468997) (lf 1004411579561197604) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 990893079265738764) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 9003074058645175894072) (lf 13892706439)) (node (lf 103916265447573) (lf 8855355975473992138780) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852417045) (lf 1004418178778546244) (lf 7852417045) (lf 7852417045)) (node (lf 1153056760913395896) (lf 6936741465019331723284) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10537361547) (lf 900827140340645946) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 8043699249423435006004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 6789140484234552836104) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 747687703466000420) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 417827) (lf 918813493921382416) (lf 417827) (lf 417827)) (node (lf 118210990497927) (lf 122604673957896) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 990866690986868744) (lf 15369543845) (lf 15369543845)) (node (lf 3178809) (lf 7969939285930133831716) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 878297594512916496) (lf 882803388868755506) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 1080973869248479256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1695823) (lf 1004418176765280294) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 990899676335603724) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 117658683621416) (lf 909834882237677636) (lf 14161191059)) (node (lf 31339772796967) (lf 900819985864507432) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 1099000918181838922) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366109) (lf 7453313349478921994260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186389) (lf 131952334995520) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074909) (lf 918836583665762362) (lf 4094074909) (lf 4094074909)) (node (lf 138553297830044) (lf 9002758780282980319240) (lf 138553297830044) (lf 138553297830044)) (node (lf 3350935) (lf 9002776810074652622884) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 7600959357463881646096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 105015977410572) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876169) (lf 882786895388639244) (lf 1876169) (lf 1876169)) (node (lf 3195205) (lf 6936804525309719674918) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 972868784883367974) (lf 1204357)) (node (lf 32438747488267) (lf 100059182333976) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416455883) (lf 860278798225293332) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533805) (lf 990882084149297164) (lf 8389533805) (lf 8389533805))) (node (node (lf 109960357789828) (lf 107214597963800) (lf 8707709980683172020280) (lf 109960357789828)) (node (lf 33538661834789) (lf 6862972507520915324956) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434513) (lf 122607492530226) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443547829) (lf 1062970465587003404) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966516703364) (lf 963865988708352046) (lf 1098987168514834502) (lf 98966516703364)) (node (lf 31339772715033) (lf 1080976068271767592) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564376776) (lf 738665108095467528) (lf 14564376776) (lf 14564376776)) (node (lf 139104664527069) (lf 8117450179329202356244) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 981897981551394894) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 7896125307828606435400) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 7969822176946659196936) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 846766895268331556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 9002839863767970807850) (lf 2483101701)) (node (lf 7315365925) (lf 927840484519739416) (lf 7315365925) (lf 7315365925)) (node (lf 51132458688581) (lf 1062972117538930708) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 945849385739436044) (lf 1957999) (lf 1957999))) (node (node (lf 5167620109) (lf 107212853018652) (lf 8707773031077955321912) (lf 5167620109)) (node (lf 93091568025198314593222676) (lf 918820090991345692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771729391762) (lf 1062972119954849848) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896633) (lf 6789149498030877360148) (lf 16577896633) (lf 16577896633))) (node (node (lf 48932092846089) (lf 1135014320561684532) (lf 1098999263142838352) (lf 48932092846089)) (node (lf 138001394393267) (lf 900818886352961588) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 6789068426640514777096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 9002956945263654748180) (lf 2105583) (lf 2105583))) (node (node (lf 270365) (lf 918813493921251344) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 9298239990318203011150) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 8117450172732132589576) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 8707755005684329529380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 8117540263416377835562) (lf 1006706695)) (node (lf 131403384971407) (lf 1135009369000722456) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 972882533879054372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657395039200723052) (lf 909830483788398604) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035389081661512728588) (lf 107214463729704) (lf 7969885255928744820796) (lf 10035389081661512728588)) (node (lf 134702591025301) (lf 9298140883638609985564) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852466245) (lf 1062972120760156228) (lf 7852466245) (lf 7852466245)) (node (lf 8255135803) (lf 8707628896098669903892) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 900819985864589366) (lf 35738222026781) (lf 35738222026781)) (node (lf 761885) (lf 738665111048454152) (lf 761885) (lf 761885)) (node (lf 1056881) (lf 9002758795676143108132) (lf 1056881) (lf 1056881))) (node (node (lf 1466531) (lf 1134986279256391696) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1062972116733624328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892551) (lf 9002956938666584981512) (lf 1892551) (lf 1892551)) (node (lf 3359035) (lf 8117540260117842952228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209159) (lf 900809545336029200) (lf 891810588123512882) (lf 40133852209159)) (node (lf 100617462112403) (lf 981896874993221656) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322920481182758518798) (lf 1098983323579875366) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16443662547) (lf 972886377069330444) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 131952334995496) (lf 945863679390908484) (lf 14161240211)) (node (lf 135802102669491) (lf 1135007169977434152) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 134155384815696) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 8117396136133673811988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 918844288233209928) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399665309) (lf 7527172404258653405242) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241853521) (lf 7453250292487068925960) (lf 6241853521) (lf 6241853521)) (node (lf 3260681) (lf 7969795170742057713700) (lf 3260681) (lf 3260681))) (node (node (lf 100617059360903) (lf 9298059812248247402512) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 122608834625548) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 945837291111350284) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 7969822193439333613606) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 8117540261217354580006) (lf 1204359)) (node (lf 837765199679471754) (lf 112155286634520) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243915) (lf 1004403881905946644) (lf 129206375243915) (lf 129206375243915)) (node (lf 132507057873101) (lf 828753594659684364) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5033271307) (lf 13086752792) (lf 882806687403638840) (lf 5033271307)) (node (lf 64324987412517) (lf 7527082315773431414812) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 1004423675128807474) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 6272631656766815633428) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 1080959579020197934) (lf 990902974870585418) (lf 5838921751)) (node (lf 35737953443865) (lf 1135020364117164072) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765696388745191374874) (lf 846751500762972168) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872513900345131228) (lf 8117459186528457113620) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 1135020368882270286) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 7896134315027861192776) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 7231970428395444469768) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 8707709969688055742500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 8117414162626811232298) (lf 4630618117)) (node (lf 1351139265865924644) (lf 1135006070465789976) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 51132458688525) (lf 1004393987374891044) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 1098971775351734284) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 107212853215260) (lf 1062950674377605176) (lf 5301739535)) (node (lf 134702591025331) (lf 7527172387765978988572) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973368901) (lf 1004418178241675324) (lf 5973368901) (lf 5973368901)) (node (lf 17248985305) (lf 747678907372978196) (lf 17248985305) (lf 17248985305))) (node (node (lf 84628054252200188107210760) (lf 900819991971561526) (lf 9002984000946279481426) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 1135006070465888308) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 7453151213295266594824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 9003001981259928535060) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 7526974222785304559632) (lf 4362346513) (lf 4362346513)) (node (lf 1026932878448541828) (lf 122604673400840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007269) (lf 7969885227341442498568) (lf 2007269) (lf 2007269)) (node (lf 3506479) (lf 7969903257133114802212) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9003001993354556440618) (lf 9597689991)) (node (lf 1966254) (lf 117653516058648) (lf 1966254) (lf 1966254)) (node (lf 130306960629963) (lf 1062972118612672548) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657395039200706640) (lf 990895278289027084) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10805715081) (lf 107214866432040) (lf 8707836083671761879100) (lf 10805715081)) (node (lf 134702322458773) (lf 900818886352863272) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241689621) (lf 1004421477447696454) (lf 6241689621) (lf 6241689621)) (node (lf 16980598971) (lf 801722102901522452) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 112161125400640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 1135007169977516086) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 9002749773083725561864) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 7231889378995314442276) (lf 17249050865) (lf 17249050865))) (node (node (lf 98967120789636) (lf 7527082309176361648144) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535120453701) (lf 105014366601228) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 9003001974662858768392) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 9003001990056021557284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 927848735286345744) (lf 1098976173398556722) (lf 40134926082057)) (node (lf 133603213631667) (lf 1080977167783411736) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071978770998050958) (lf 882810541734133802) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 972888576092618764) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946329107) (lf 810743601377476654) (lf 1098986069003206724) (lf 1946329107)) (node (lf 135801968320663) (lf 109955995140136) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 7305757411287486660628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 963880284506996808) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 103916332548252) (lf 927851479636181056) (lf 103916332548252) (lf 103916332548252)) (node (lf 1585337443753328672) (lf 8707628889501600137224) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3195149) (lf 7231952429390097743908) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583015338118) (lf 8855355968876922372112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 14965932044) (lf 14564270277) (lf 14564270277)) (node (lf 15906726091) (lf 1098959680723648524) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 7231970444888118886438) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 9003074048749571244070) (lf 1335435)) (node (lf 8633913991695749628042) (lf 131948911853592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 1004411578487455764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 972868784883023884) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476885643) (lf 113260637044760) (lf 8707746009480191049784) (lf 11476885643)) (node (lf 64325524332597) (lf 7527091322972686172188) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583965201) (lf 1004406083345154104) (lf 7583965201) (lf 7583965201)) (node (lf 2023607) (lf 7231862348601457147924) (lf 2023607) (lf 2023607))) (node (node (lf 14429642887) (lf 819754099167117364) (lf 8707854105766852788298) (lf 14429642887)) (node (lf 12416639157) (lf 6715425586424339398702) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 74772159496200) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 9002920916466635718676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 8855401035659521736776) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 8117414143935113560072) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 882795692287361060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 7969876238833885413418) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 963870381587218456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 1004403882979688484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 882806686598234124) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 927848736091652124) (lf 8707836081472738623544) (lf 11745239183)) (node (lf 99517816152213) (lf 9298059818845317169180) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852499027) (lf 1099000917242314812) (lf 7852499027) (lf 7852499027)) (node (lf 16443449529) (lf 8707610881700160389140) (lf 16443449529) (lf 16443449529))) (node (node (lf 6107144219) (lf 963870386754863158) (lf 9003074076237361938520) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 8855337974269622157364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 8117233999950018412552) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 6789149506826970382372) (lf 2023647) (lf 2023647))) (node (node (lf 10805805200) (lf 810727101253877776) (lf 10805805200) (lf 10805805200)) (node (lf 98531217785703672605851654) (lf 1004393985495842824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 8117477194329896861704) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 972867685371740196) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 7969822200036403380274) (lf 11208351879)) (node (lf 1966224) (lf 918844280247222296) (lf 1966224) (lf 1966224)) (node (lf 129756131049668) (lf 860288695038050342) (lf 129756131049668) (lf 129756131049668)) (node (lf 1974509) (lf 909834881834975244) (lf 1974509) (lf 1974509))) (node (node (lf 5570453523) (lf 109964249595944) (lf 7748524331441874059332) (lf 5570453523)) (node (lf 9002839869819446395028) (lf 981883680853491752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 122609103142986) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 117658683621440) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 8855337975369133785142) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 747672310303211528) (lf 139103053652125) (lf 139103053652125)) (node (lf 3219847) (lf 7748398213060121411620) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 918813493921579024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 105014769303564) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175128777) (lf 765693303332175884) (lf 16175128777) (lf 16175128777)) (node (lf 3506497) (lf 7305676356389798494246) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869319544422404) (lf 107212852920344) (lf 9003001997752602951730) (lf 79791760605869319544422404)) (node (lf 8929043885775664726162) (lf 1135026961187029016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 1004423674591936554) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 118753162035212) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 837765199141748782) (lf 8117540277710028996676) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 131948912050216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 1062968272133914712) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180253) (lf 7969840197942238478356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270363) (lf 927853684363739212) (lf 270363) (lf 270363)) (node (lf 1135011022429913244) (lf 927853678659469376) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876647) (lf 8117369107938839773192) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 7748461263454904713252) (lf 3490065) (lf 3490065))) (node (node (lf 31338833174537) (lf 85764591550488) (lf 31338833174537) (lf 31338833174537)) (node (lf 972888033719779464) (lf 122610042732556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250187) (lf 828752495148040204) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 882796791798988838) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p33765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493c8e89260a43f487c25c84d3099e3c2a932c34f24c9487e90f84c709863c3290fcf2b09b643e25a7cb4f243e28541868ae6a43f0c5c90f52698daa157438d4b4f94a22d3c1878af6895f0e9c2575001a002400c26d8ebaa003134c2678eb29d7349a475c84db200149a626384c31d65499e1b092658a9e48fa931c1c90ba245ac00581f8a4c306b41a7813d02c5497e26390faa4bb054c05d81a6a4b706bc92cc82b02c61e3e3f1878ea47f06ec91f525782861b3c92ac4a50a2d494e36b8340a447488c7d08e9f09823e921dac0430769494631d86390b4d493e0d7854f0aed493645788db11ae0d3c91f524b807e0222924c2430431491e125865b04ad48162e39204a48b3c4c88184bb21f9490e79b9107098a44e2257c67b095d40567609015098a402286acf0321aa131486644af81e212ba920c757235e48a42d34e539ca637942628e4ca47f1d4c2bb91b922ad48f61d286030b4d48ee2cb801b03f10d0e1c58342a473010402d8088876f114c1db523780920eda91ac0e7096148ce009801b011148c6914922ca45f314c62684b518a148b602d81f8a45715a42b584aaa45317642ea874684d3071c1345227874e039c25752258dae0d0a911d2231d4a12f4754522389ae13147e451af8eae46ba910c3a7095d487e51d830b14a148762e081da8ee320743b8521b91ca228418b895ca43300fc047521787460fc42e783cea42b072c2e881f4868b0e2c1a2521387161b5c1a252118c06028c10e520f8c8e190c2d34e799cf204bc0948de29cf339140938df0886b39e421a8e6708623a3a21ace79086a10bc7344435886a39e673d8e79088e397a906cd691d8a04a4814520b871619b43388346a41310dc21991048fd720743f541dd8b8e01240ee52078cc2196c3a352058092076a901cdcd1bae130c6d75141a28213642608dcea28337342638dd6904f162c2c686e28f171d4c1a781ad02860e1440f8821104e216442888290f9e1e2c3ef832702c6450413080f306060b728acc5db22b1480607f8162a3ff16d42e891cca3fb1cec39b873503e20c040ce8250a3f718cc8fcc8250c1b20ec41c86548a8f1d24365860d0a8e1bd4329884f10a220da1cbc74b070606ec1b18396a3ef18cc3078652a3eb1d341ca51f38e9e127c2bc51e583920b5c8f251f1873610f42d583aca3df47343aa8746a3db0e8c2b6856b07a547ae35986c30e8d47a6128809d0192107a3dcc8490f71479e0e482cb23cb01140ee51e3818203627f4cfe9040207fc7a14fe99fd207f47bb51e1a3c216c42d69108a3c33e9c2d48fa8a3bf03c425951dd80620eb403d87e78ed61f9a8d9c3832365476e01883aca3b343c42258e7ea3af15ac3168027028a069a8eac7d70f5f21643d751d38322068c06c51d19042473e428878aa2ef1d3c318846f0caa45dc40251cd8da61b442d341f7839607da8acc1cb22b1439e8e690f5238e439a8e6d1cd086610c474151cda232112c73951cb83fa3f0a8e4c13f0a31471e21c84311cc111de2b680c908ed47166d48dc90896347a8e1d1c321ea112474151c3888e113473051c19d0244b422590f2a37f16d42fb8626a37b06ec8d991bb8af246e63ef91b79052209a8dac387061646ce0dd8398864f1b3c0a18326a3630e2c36f91af8c721d1a8d6c56907161b843a351ab808e0eca8d4c67b01e209fa0bec66b0d36169a0bdc17b031605f25a8c317061e2d428d3c5c900aa0f028d2c09f0b32165c2c9821f029a009a8d1c07d23431e5c3b5c84b0ed5467e2dd85b5232f42fc8cb8e44a33b1b5c3a3519b8eba1f928ccce45087e42ca8cbc2311f014656354812105f91fe63fc88490fc9464e1188e44a323008400683b48cbb197432c8746a31f1aa409084f4a31b06bc0c485770f22216440f518b8d561ad43a351898bf2169c010821c821f0ff404841098b760762049c10f001e0422048c093001602428c3c6b10d821d1a8c0c3a5230146162e882f100c607e28c1c7210209460630180a3083d45fe8bf8f03059a3b828bfc2d3058a3bca8bec2d305723b7a002c3a107ee0ed2001c005000645f2390c0e301c2069a23bc64908ed1c7e38f872b0e41454e0e782c322a545f633382688f4f15b423b47678ece1e9a3fac81d0fe945ee1218258a2f319342f5517790b220d28bac8490ff11fbe1d083b68ebb1d743f751738742171c1db48039076200a8b7c3a122dd1fc63af87fa8f9b1d9c3e647bb88b20eda3b1c7630f751d7e3af87f083af072416581d6a2e30e841da47a190961e828b7c5c3076d45b6017802b1c11076e0e481da8f3f21243cf516b839216ec0ed51699bb638041638dfe83bf07240ef5167839216ec0ef516581a6458e412877d90761df28b0c1bd02ed18b608d811f004d18a6316858b0c51457e08e8119004d457636a814b0a65456e05a80d0a2b3019c0fc4187830e061436683290dea1f3c42c884ca2af0e0c1cb51558136091410f515381ca19c413f5151831a06540bc514f828e052c210514d831e065c0bc514b89aa12f485e505ba292416c8a58f99051241928a4d149053e0a1c14d8f72a2970a341518f6aa0b7416c8a4d14905260aa47b451499f0e0a3c831505b9eea416c14b9090a28f127c4f25145892e27b28a1d143228a00ac0178ddaa28b450c69480351a19450e01680330072343a8a0c1bb0729) (ReplayFast.packedGroup 6 0x20828abd15702ca1e343ef40cf816e033a983c1ef04ea009a972c13d25c94c160a28147004d4b961ac92e4a607145c25c86eea60319bc91352ff834e0bd412852fd9032201a97dc14924254be620192f78c6e11b233ac6750e8d4bd631b823ea5e747cc978c82510661942977c04503bd4bb63ef91b70af54ad61b292b4a5d702d406752e98e7a0942973c5550e9615e2972c6cd06514b8e2fc8218a5c3170c8b852df8e9a4b768ab92db8dea20c43ec52d9836e02b496352ab8daa052c95551bb837646ea94ad2950ca54b5e2bd9281026d4b563ce87ec81a701cc28580d322c615ea969c7af0ef54b4636784030a314b3e1ca92cd8f1204da965d15f05fd4b263708536a53706bc24f80a923e64a6c41281850efa033a963d1570efe033a42ad2990ca51e3e3c78854a58b08c471652c382861b3c19452c19c6208c482852bf8ba24af602d81f6a577086c1a35245a48a15e295cc5d103ed4ade2df83b0a56b1d348ab52b38b820762958c14b0a694abe2ed83d0a55b065c06c52ab881e14d294dc1af25354a862078476a5271d2495091f290b71b3442d8633041620d43d787cf252608fa0c3c6cd0dea061c42687af047d4aa60aa86e10a694a9e07d81628caf0f1423c873d09ed194632b87250ca14a960d692a2a5432084412883110664a82951c75122ad4a8637a87270ca51dfe3bf87de846b06ec3a991570fb21eb411a8237089a11148dd529f8ea6455a94ec47704b14a6e8f991d102c946ee3a991bb22ad195631892950ca94a663f0883ea52f1d6c3f25295a4fa15ea3c4c7890fbd4a4e0c28328a52336546c284db1a5d4a3e09f92558d964952946c6310ca949f68db883ca4bb18dc12052498ba248b23c0c0d10f021952922c6f5248320c44105231a2c60342904c04522cd47fe232845f081e15928fbc50924d947d63b2881ea3d3015c02c81a6a2cb127c8b291f28f031e0441f51dd8c7a11e28edc1e31e7d471e1e284f6a38702dc06851c18082459a3e9c7d3105546f60058017021946d60e592408f1715043c551af839649f28c4c1cb246145f61cd91dca2ef0e948f4515ba43e491242dc74923ed21660e6918890af0e0c8de4851a3864702427c48b22ed212e2b4925c909310e490448478da646ba422c1cb24910ede1d283b69083072c8ff483b870647d241cc39b23b520a63a991b4903b10ac8e3481b85a245f2132c1c704c90e661c18398847f0e2411f440d873e10323f1c1b722b50f061ce83c085d30e1c17441ed838607b20f4c1c303d107ae0e181ea83cf070c0f3424187120902204c39f081108f61c4823c83ab07040ea426b838e09aa133c1c704cd0e561c1839487270e0c1c9439187060e421d6c39b07590ef61ce83bc877f0e741df43c3873a0f0a0c4c7e303111f863f187e08fa71f8c3e947818fc61e023c6c8290f19202e414880a8fab20a440d477f90521dfa3c4c8290f111e763ea879c8ee71f543b94009903a0022419c83b1071202641d88088f6b20ec3da47ab90761eaa3dfc8470f7d2056423881490632144427481990a220623e8c8510fa11eb642887ac905b2164416476590b21d9240bc859102d204e42c8812900b216440247cf90b21f3a3e0c8590f8120be41988408f9320cc3e44811908a20423fec8450ff91de64228778901f212c407479390921e4a3adc8490eb51ca642d8728905b215c3944587905e161a3c9c82d0b0d1e46418858683131e4c0c447658f220622004c76500111d863b080088eb71d6c004528b88ca1082944c0470fdd0ca61c28328880f0e7c203440b873e102a93bc1cd24ed1eee1d087baa4db06ec93652538716494a1dac3a1076948b60e5922ca46f0e8491b523d839a48f2912c38b244948d61d39234a3e706e48f952878ea646ca8efc67b23bd0c9e1c283268213072408451a7873a469a8d5c3a1235549d62dc8004a2bb15748ae41d7808a075a128c38f04a107660e481d888f715b423d4217839a085a10dc1cd043508660e6821887670e841d9452f8ad214ba1d8c3a10761108e1d28422883b0e9420e441b874a106a23ac56d08e911ce2b6847288f315b423c42fb871a0bea17fc38d05fd0c061c6830089570e9c255434787160d1a1a0c38b06810cfe1c5833e83f3072c0fc41f5839607d210ec1cd043945560e6915484f7073c13d427f839e09fa259c3a7096512b61d384ac83e7072c0f943d187460f4227cc56b09f113de2b584f689eb15ac27a42f9871a0be217ec38d05f90a0e0e7828284fb073c13e4281839e0a0210fc1cd043d0f4e1d183d2879f0e8c1e743cb87460f2a1e6c3a30799107e1d2841e88430e9421044b1874e12c2278c56b09e113ce2b584f28a6f15a429b45338ad214ca298c5690a6114d62b48534a29f0e948a7523b874649d2915c3a7245548460e692108b4b169491d51e58b8a47920eec1c903b9463e2b5918ea353073c8d45195871a46528c2c1cb230945be023916ea50b05cc0495283826a4a064118785908e1e1293fcf7709b63e1a93ec5d103f149ee2b78f7ca4f34004760901b09a2402280ac54d247d1ea642387a88f87211c3e148438fd6210a75cceb9202949de122809b04351eee2df87baa4eb019c2ed83d2a4e7073c36b86d10505031606280c3004d49c6009858f03b549be2cb801b03ed49b63a98576a4d71d4c284854f01f6)) (q (ReplayFast.packedGroup 6 0x4fae1758320a7d315ac2b493e0a7cf130c5fd53e58cde48aa9f1c1750ac54f8607384aca3bf0e9c8ef53df8e2a05cc2b253dd858a07629edc04124392fbe15681d497bb2fbc91d8bdca5df170416892eea7b315a42b693d78bee106a9eac05d07991bde3a586f6a7a71b840aa8344a7a30d941ac8a44a5bb1d3436592dca55f019c957535586e248929a9d35526a62ae28cec75723394f3e0779220a55b062c95653cd80aa07aa9e5c5eb0c7a47aa5f1c5d117c5102e04b843708154f261118d76a78f173c1e753c5865648429e0c32b04394ee636a852ea6e70dc410e534f8bf2189a604c243266d1a9635285a6980b180c2104c01848607da5fcc5610296159a5f8c14b0a6d2fb634e850e97cf0a5c76b4be1812e17bc5f04be385d607e25f0c43908112f7e22583ac97a71a4438c4bb58d524d3a35fc035005e3462334cbe10cd20a14144937317c519a66028be704ca30042d9803d04f612f45fc866f09922ff435f936f17c62fb417381fb0b9201540ea81ed081b1e843cb426585aa0e2c0b993c083d307a45f4420f8b62199c0ea82690f721e520f4cbd7274a09ec01e85b317c22f4c14a80db03d22f7c9dc8be305ce07ec0ea87950f3e1ee413485810cc619a40f68bf9009a014402a8bb517da083c2688bfc841f0e2c1c783f309ca0f449108593003a087a0f4c0db052a16cc01e84c509ae134426d8bf918022ff4604866f03d21afc5f141e984f60b9c0fd81d50f2a1e7c3dc917504d209942c2858103d207b4107804d00a201545da8bed07e613941e684ab08ce144428d840d17e1455e0d69156a787197c8df53c18e260dea9dfc5b70d254ef638793bb8b7a1a4a9dcc4db09a2302435f8bfc980b08841178bdf26fe30129dbc2e706352a76094807e95072a740f18a82a76b039c08353b387160df29d8c58104d14ebe32f8626a75b0e2c1c68671058209f29d5c79f03d54e969d28bd317d249d42628bf8a75301440938078a74f197c12d53a597d20e348a9927517f2130c604440b8a26102a63bcbe9044631da3f8c7f108114e8e0059170800b16dc00253a1825e4d9296ac1d525aa0eb29cfc7f50f214e760b98106a73716242c98626a733039414153758a3612aa569d37515a54e5e029807ea72b002c00b810aa7270e2c1c7938d8c06028c10f427ba71a09ea9c8c5f108114e3e2d8829703a94e361c6838f24294e2e1f783b4a6f704bc03f4c5b8b724a2261ac4e517b701741e8427b84f630d49bd8c5b04462f6a9c4c799105e1a0a9bdc27b186a4dfc9bd538787ee0ec29c2c3f7270716e41d8527587160e34637c0f10cf60a0a636c5f70c45010e1fd80430765318e32f825698c3011c93a4c0f8432085c2c5800d03b509ee13d8c6105a2303c1698c6318dd31865ed8c6d18c14e06022916a98db08cc1138c6c98c7136c9028c6298db31b462d937f87160e3c971537d8b7e11641d853798b860ed29b7c4e5244d317e27283f118bb173c1e84b2381ce042a58fc5c307f20ed213dcb2318ba09ec58f4b23a6f230d41c6936f163f0e341c78c5f163e0e2c5919379186a082c62d82190bf24dee636823117b54de698681dd18c631bc90484db181d4dc61fd937898bf0e34190937126ea317a9bcc5b907694dde3379234a6eb4dd4185830f14514dd6506830d15a94dce1c68320a6e309ec62e838d26e230d49b7c28926dd4dc613d8c5d071a4dc4637828d26dd4dc613d8c5d071a4794607828b26df0c8462f427b87160e3413e827b26521634338800f181e077c63782ad18694db61c6838f00b607ca963c3850d9a20b24f6c751036e4b1a4f3c9ed093e122c4f349ed93da12345cd44a98b2a0f3c25484f88ceb19e433a536b8d9a1bd297bc0b925ed4da604e845ea6cf06f40bc5365805e08042d882a326c701fc8d0d1a103a914ce0aa86e10a651bce3a586f2a6c302ec05e80268eff1dfc1cc535f8e9614fc2bc51178a7a100c23f9116a6bb1d4c9ae40cf83721234067535d8372126c2bd535b8d2e045c17453599442183c50f426fa2be009c13782fca6af364c0948ef0a6ab12642428acca6a7122c55e53518c1e1bda9a7c12109f14b5e0da92d6a69b06d409b511f8b2608720a2c14502e943ae21a884921d6112c88f40ef81de03ac0d3534b8aa2154c29e8acea6934d242a88555140d4d26539855314154d1e0a4836f02e94d161c58149034d4d0e0a48344a6831534284923ea627086c3209312a67f19240648478a67b05b4390533b8246069a99cc04702154a7e0dd87d184160d343678143253e0ca43e887d8a66f17e410d423fa3aa08fa97dc37325f54cd60dd929ea5571564955533388fe125c24889e6a66305249125201827e1514900532f80a207b2996c073026d4cae300821c90131b2c37a432790122092131c263064d4ca6072827aa64f048427b46f38aee490437941878416061a922c74b24894c961d383a50a614c8e20a81530a69203620793228313062440653238e561cbc990c535032e1e9a3c7c78f02c94a4e307849f25254a5e94b83aca63f1c9c37a531d818218f423c81bd0c3e478c0bd871f08ca00fc2db83f522e145360bd914d02f2036401f808526094c6e390810aa63300fc8f48026a62f436477f84db21954c569208576a627180c3d35311807e042a987c2211c114c362e281d8a617183c32853099032) (ReplayFast.packedGroup 6 0x15e25f3cbe71f8a3a8c14c8f6ca3a34744a3c55278e9615342bb5525837a522aa91c48b036a4a52a90c11b0961547e00e8147292d2bc61aa8af0aa3b1e24452551b8e9e15eaa8cc74f0ae5535624594d4a343468403c5509aa123722a8bc72102454a563a79294aa2b03b40d346ed8dda1ba486252cf8ea64b3aa89c12105fd544601e81d4aa1f005c045550d89122d32a85c3730e39542687a83db22194f362e493cca08b40f482283db1ae1145628a88190fb11e3e09f878f1011541ea8390e307c24402a83c3db07ce444aa82c47f161d540e2458afa86ff0dfc29a550187fa023aa7fc32b05bd2f4e39b872f17a5060e0c18162a9fb2d3424689daa9f714e423254f9939a122c4e454f780c607e2576ca1f15fe0c3457652cf83664b3aa7ac2991d2d3eee7d38e1108663eeaa79c05909f153c62848a1ea987530c7d3843f1c2153be3078b82a9db183c3088b94a9d7156438b54e9a9d253ac1f483e31a9553ae7cf83e71a9d53a66a88fbf07ca3e8a5c3cb8108fe2e1aa73c155068d539603381f6a9c712145c354e1a8a62c22a6cc06329b12c4630786111621537e02894c6a9a3353ca688f9e96c704540898b6286ff05540a5837e89d3019427483d0a997532c57f54dd8ed201f2a28c5c928a201f2a6dc00d002a023aa6cc2f103f1535e1ec8faaa9a7534ca6b8d4b07b23532a6bc3e107ce3e6aa6ac1bb2995534e6a88fa307b63eb2a68c3db1f55533e198821ca99b039413f54b9a4da46e4a5c54cb8ea64bb4a5c44b381de12caa63c031298d53261fa805d278d531e03e87e78fce20e2a62d4c51f3a10e470154c5889610c470354c3887a111470154c1837a05d258ecb0f0c262c72a5fcb0106ae2bc2a5ec05d079d52ee33380db04d5529e580836d1509528e06d9474a8fb005410d5307839e4c1a069c1b101a54c762af931ca74b142ca534669a74a19a29d4c53b28f94db60ff93a8841f0a5c10753518e924d4242dc35710b546269b69188a2ef0e3c8bb54578b96528a97cc5bd28ad46761c5919c976315345d852d181724be20a1c14325a14a3e2a2928ea96b16cca5a46bf807a1afa95ac1ad25694b9e0d792e6a9731d4c1c954b7808245aa8eec0c123b945762b4915ca96b00f41d6495392b6255c23e8952a9670de4a58c3811e8705241a34e959e9e3a5426d8f42a95f146c21054ad808a05cc168810ca3ef14ec8fb514d837a4532a55c05d07e64862993c6a9264d4ede2e585cd0e8d30060fd8289276d11be2e88c00808716e402143278af20c9c23749e793f6279aa54c2a1054a355aa53c077061e4d32870c065079936de6db83e507be43826dbcdb707ae36b2254c017023612a2a52c5fb0845528e2f985b50b4d27ee24d8499090a27eaa50c55b0961527e2e983cea93b01840d3549b8922126c24289f093ef126c24c849113ed5266283850914d1525e0858176a92b06f405e81a6a927347ca48cdc90462353a5f3cbe7052a0ab483b4be797ce3ca2a47c50715ad19a63348be8a91b19d4140548b8ada03040d348a5836604d2451c8a3114a169aa44c5090a9e3cc26becd7d01fe03ec5144d7d940603f45494b899aa235f41478d9c970b2e142a08ab309162ac25c2cb8509162e22a43c6310c19521632085a690af1d4c42b54838c1e1d2432954818e5e1cdc38b547f837a478a9f8c63127e151c625d84d309a251c4668547d89fa495c9848574a8f706e4246935ea8f306bc0b253e7a7ce2faa415c82b0fc24a1a91bc5c7246d51de6739417190551d63338268a8e70ab414c8c3aa8e34f94663546f8b8a0b4c0ec546d8b7a51ae2fc9456a8d351a461d82a7190d51a614a82911881519e2b58569245612b42c69465801e45c2a31c4552815518626684c119e5517e0ba8564a8bb1c642b254358ad615b4a1a542f8ad615b4a17545b87d650c2a2cc4fd1435515e3888624a8ab01040ed5453890a2c525eec56b0ada2f72a28c1eb0f3e1da2a27d44f05120a6c643544f993e0a3c642536380a24d8a8b2c1b922c9513618981350f120e52a25c04503b5512600e800d020d511e1428092a88b11a4a10544389be328aa20c2c7012550fe16b82d10e31503e0b98569281d50f602282d122cd4f7e2b493dea87717e410e54398ad21c3c2b05437808a4872a1acc372476311a9dec67105864ef2a19c1bb0ea60e648dc926ca7c715a49f187130ac150c62b5850e8313062423653fb8ad615b49fd542f98ca48ec660542da7d2331a634c56b0ada31a491d8cd6a85700fca0dc05b011d33665e6941b19b150a62fc8624a4fb49f4329542785a6077aa12c67101ca0b0c140542388ae4f629f1c193033615a48b793e2a84301542e483bea3db15ac2b484ad2456005c2ca91eca83f1ff45f0541d82e60e02a0dc56b0ada01741f783cca8331164944c5bf2511505e2b4856d282b028c3018422a82719c4140541188a6502aa07c7130ac9503606684691361502e2b4856d083a106c006858b0fdd502623f848b14e1501e535849514ed50163928578a80715ac2b491dea8030cac1bb53ff81ca042a9fec71d05921c5a97ac0b925e94fee1f993d4a7f315ac2b68a75091629e29fbc1af27eb47e42bc4bb18ad615a429d8bb0a3671d4c8d9823f817218dc11f53f38c1a0e629f8c74f093e47e48f953ef8ea20e4a306c60d0fb94fb625b93e917f5))) (q (q (ReplayFast.packedGroup 6 0x58642d995e500d93dbe7b78e9f1f5213647d24f6f9ede440c88384cd1e253dbe2d895e52006134c759404f877218bcb0b804f2c263dbcb0c84d51aa53dbea5a85b30fd220bc7b78dd50992375a7b7c68309aa133c333907a809f013c80096152c3216bc421917d0cce3dbc0948e98ac333f4c2648fd6908716bc3418843107158567d48fa509963e8a800c1fd2c2a4004036d01b09924072027c04f00da227c42788a6ac2f23bcacc88d8ac2b400c80284cd1d65584e6d78d3309b236cab08cd2909b2355a7e5cfcb098e3f62b07d60f09b6131485e560fa142131c84c560d9fe608947ed560bac1634cc69d84c31a85582eb0584db098a373ab05cdb3098e36aab04c4c51f9957960fe95e4abb710f4aba55918ff21022532cfa11d3e131c7d44a4783fa576a511c6c52b22143a3e8ca51148e288c3e88a64ac0f215c52856058b96580e2da85eaac03008c0e795ff820e0b827f7cd8f1f0207f47f754e3a47e538aafec64904ad57161a795c4a4cb2364456926511a94fd63a793f4abf7215c5bd55f99b8a3efc0fe900eabe757c4af955f7a47e2bfaafacb75062e297aaf8d5f52be2353aafac1ff04023d1aaf9cfeb1efa07f46c555f183f6357aa6acaf7161253545824b9b88fe2e6aaf7c5f32bdb16d431355eb8496095aaf4d5db2bcf089470a53c99a4a4f246aa55e580a2468a960c2252581577eaf095df2bc738341158f60abbf576caef55e19a4208ac6b955db80a2576aaefcfe10446387a126c24d2add5776397873d2b35576e2d691a2ab973a9c0938f80a34700bc8d181d4a277088486b5135a26a12dc267913aa26b44fc2619134ab6b527cada80170961386e02980511c35564627c92352b22572aaecc5af298d57461158f591a8a3d5c1ed95d0abaf19ecac855d58b5a0752a1fc7370e5e50faae9cd13044a343aae8d5a52b9f573411582311ead573671382251c05572e16c871305bd57262d591e0ab8f35a41128d46ab4b16ac01888392aea1fb402980510f3a07547a2556b80a601448054bd38e7a54d4ab584f08d131cdc397871917a61a22ab5c4a7241d2a8e5518aad06aa2d929fec7370e5e55aa952c7370e5e4ff28fcc74f23f11836ad2849509322dd2249c7510c1a4a9223ec47d0926121c560447d958e11f45664aa386c20d3455155c5827a455aae1c1950a1e158c28f84f8ab83392421690aea0730dc41a24e599cb240e41118f96ab7f142450355bd9d064344113904aab770d545b355b98e8a1d0cadbc0ef09592aa61b0834d155156d639e85d32a6e55daad9cf2d09863c3aad8d4e316ef2ddc5bd54e38932538aad7c0ef0cf956b63a88398ab57122c5c64b5f8ea2194a5adcb5f09162d6aad4d2f12a314bb69769286ab4f03940834b7789162dda3dac2e90f6a08f2a44c55f255a4d9a8e8c0fb2911291652d8a0314a629140d780af092a4742ad2cb8109222deaad1c1bb2b431d4c2bd959fa3724cd2acec7510c9d566e34686c6ab331d443279597a5324a8aaa9d2532aa64892acac18d033a0362abec3a307420ffaa8ad51505051a26344920e8fa74b9c3e992e4a1d710cc85548498e8a1d0c2fe821f2afa026c0d34435886a43ac424844d089243b2953c9d9090a275209dc48d16ed002609d80088f8b01540f645578aae4a9a3dac7b50f89564e0dd857aa3a3154c8e849e393c612544ef559181e212c2887d0f7221e0f6c6e5558fa666526c4f2556584da55941a1558d893e125c5c043278e960c9a034c3c900d127f624289fcab1735441ef8facaaf73714abd90b2aa5f1cdc39e952ea3a304f48e8555d89325572a8ac7450e8603a4a8a55898ea20e52abec09f2af9561e1a88aa2ab0b10cc7884f719d560a647b85583818211d276ec2971db902f605e8068ab0306ec0d781b5140555fe87f8dd107b64442a83d5071ba555f62fe821e9b6f36dc6e290f107b6442aabdc1271e4555e600e8280aaef174c1e555318b1255da5aec11502262d725c3d5352a612dfe5c3848b092a2dfaabbc58b0c9555d62d594c6aae717ec20f49c9890a2722ab8c061079d55be2fe821aaadb027c0d3556b8e2e0b4c38e5569a27e0a8c7e8556784da4d54ab2c19505f9558e4ac847f12b9558600a83cea31b150409f918caabf17f410c51198902100c88c555d89162982aadc663241d55662e585eaaaaf06e4246857a907716542cd864a830703ec0d983650aae20ec3ed87df0f0a1e340c155558c3e116a8dac7450e6e1d0c39e9251236a07340e7954e823b0bf417d811d03ed554e0a8821aaaa31cdc39e82772a9f0c040ca8346aa9b17cc312554b82920dbc1368342aa93072c0e782fa8307060c09a55478e6e1cbc1ba8718aa8b0ae438c55438be6189aa42c645290955060938ea2a50309cc1a141338a9e03ec2ba9281026554fe3a287430e42041aa9ec2cd0e3154ee2b28462aa730b1c38c553789ea13c408f83ceaa6b0e9c1d184f0aa67073c1d3867b0b4d4a0e13882fca49f14240da80fb2506493aa98c62d09ed47468e88574a4b3121428381af0a9e4962a90c4f72a4213c297ec09b0435050e0a192fd25a154be29b819509f14e9608993a4aa5b54b423f849114c154b652f848514d554ae2ae92b0aa530cac10c5259a4b215d298ac12106011bde98a86f6a8f3154c0558e8089c7045c2714a9981f603f454c525ba4b6) (ReplayFast.packedGroup 6 0x479a951c2312bd1432e39b872f058a54f27a2c22b04663d52421c30307aa013c14280cb0e6e1cbcaca95eb0d8a1a3438c82570bce0d2416282c7048e210c7ef90cb24463d127d8cfb12ba5488e911822b04623a5c2698f66a447479c8b4d16909a6384a8f3c1fd2bcd432e86591cb9a4208c46a850cba19608ac7f08a471ec1432e70f8a471c19415e96095e29fbf415c7ef506ba022472c6e45057a79241ac82b8eab09a63f62835ce2103fa384282bc1fd04463f8a7efcdd3203207f47e848438c921cdc3978719058e0b14aa39581254a0f54142864f2bbe210ca498fdf045608c47ae4fdfabd23822421c2851085397ea828b149087450c11d957d07aa1b9439e94f10c16210c1f684f72c32483c3318e5f1e8b3d147d8c22b046235127a2cd2709a6343272fcfdf1e8a01f43b4876f0f3e20bc3418f4f279a3ec2421c6491cbe1924372861120861564a52801f241e198c7ab88432ba53d5e11582312c363d5a421d5cd2bd2210c2688eac9cbf117c821881d903a111421e8e5ea087122c585464fa54a14e4181862f0c9e40fe8288e8b04463f4281cc445085639da80ed4b916fd3ff6582848b16113fde94c959c8f171e2c951404f809e58127afcf5f093253827afd29529953b26aae8a6695e356ac5c9478ba5322d7a027c68d0f161cbc39e86c70e6e1cbc02796210e36095c12392052bd61e2c1ea828501960b1c5788ec91ebe350c2668dd69ebf134c2658d3e9e5b02649c84ec99aa23af669082231ae52bc675e8ec915e23ab476882231bed2bc657884cd1fae088c82b4ec99fa63a3411190529d7b3cb426984cb1d523b2475e4f2d9e5a13647538ec91d753cb67e790171d9316c4af24e918976133489c4af19d2213346fb406d89a6132c25c8f2c809f57ac3c5957d255a0f542f986e5050a032c39b83ff0b6a189c34695dd084a095c05f824701b240e40d481bd009e072416291e7241e198c0368af116272c4c6a184d11ba92c4e26d84cf1a792bc66d68db31513134c699406d80da2a244218af1044e414c2688ed095e33a342688df695132a24735822720852a265448227207e134c7644a899cca134c6f3406d80da210c78184d121b101b686590cd09a63bd2027c5f30c4e1094544804f00da483c5788b131aae352c2678d5096273d7c6ce8d97099e368a578c6630dca0a145788b131c2a210c7b382271c2538567ab82271c052c4e7cc88431f112bc633186e5050a07f47fb822d04423852036c0112c01013e32486070dca0a141a4871505620b1c027920f0cc601b4b158af116261354b0e4b139a32088c6b64af1962636ba544c649060617cc31384250c0e1b94142862f15120d2438a8ffd2c2e58ac907866324452a2639b872f0c5e1c6c29c8a890c9f53c43a7864f107a20fc8db87e10af256b4a814a89951240141b08af0a00b39547c9822320693ff630386e5050a18bc1a48715058e585caad806c9ebf08b4689c2211a253cf67b38f5709863d7a759c4d5097a373a6acc7450e864f3a3c5c68d0f152a264ff8a8b2a462a223c5d5eb255a565427d83d50be61cdc39e86c505fe095c6ac86470c9202fc12381c9243a49c490285c1008a036481c85a70c4e06a40de86630a1a1e2c75987150ab20b748ef960a9d67584c58984d509ae350a589cd3f09b6375a3c5c5f30b82189c21292050c0e1b941428eb30a721c542ac82dd23be3cf43c58af383fe3ae23c5caed0e9e56a4245857715e62bec589878b15113fde7fe88431fed3cf679e88432c1e3bca79ed60f1dc53ace37282850e6e1cbc317871b06920ae479e90052c6207fc759884309ae3b02759d00909b23aca802d00510863cdc80e962720fd40168028f0f20d6589e0ff9625824e0b9c5074f3d850a3cf4b12884309ae45fab12cee324cb13648504f3da13a210c8624d598e7a57acaca86c505fe4ab427d83d50be61b9414280cb0e6e095c32480bf048e036481c81a9037a3cf429c87152c420b8c16d80e5020e0a0c00986630b1a189c21283f124ca3564b128d489ab335649114ff5840207f47fa5265a4ca58bcb138fe903fe210c7a756278c0e58cc57695a909162bcc1a68afaa4cb589cb164f3d8e6e1cbc38d84fb07aa17cc37282850a1a16d41fb83f10c4e11741d28f3d24ca58acb1481fb1ace357426a8d62ac5336446ca84d51b093566b1481fb1ab2088c68852658be616d4313845d074a109493294570cc6488cb15cd531aae13546a552238d7e58ac0ea879b0f321fac41794b50d0636ca79ec5f30b6a189c2128349050a58cc7f48f3d03fa08047fa84d51fe13cf67f4828524460aecb1b81ff1e9e3cf43338842ac6f3e1c7b486672c5d488e16f84af244558d60ff8f4eac4f07f41009626ac6717cc2da8627084a181c317926528ae198cb16962f2c632bb4acc8a132a462beab17cf8710863ddab16cfdf2c5716cc2d89043044639aab14cd15044635a2b13ce1704463f6ab12cd0f2c47089c6a2562188b216fcaa1561f9a46088c6ba561d9a4e088c6bc4fdfa346579470d805304463f7ab0dcf6709b63a5ab0cc8810a06239ab0ac7450e6e1d0c39e92069e8b01440298f44ac233b8c77984c31dd5493692681bb11b5569e17195a705b5124e2458492ab5f1d1439b87430e7a009cad7920ea0f717540fb50018baa092c0fb4f6fac22354a036cf6f1086)) (q (ReplayFast.packedGroup 6 0x570a876c5d52195439e16c871105bd432e32c96048d23163434882e305be0dc4a8a50618e2a1c3c171442b888a10ac72045d5809e0b3c2ea4f57a1ce207640e90ec9d133a247ab843d088a38fa7abce430896425a744d0b7213e10fc7244e2f84623d4a6acd0ff1d1210cc88d4a4d82964d9a2eac3fd2bb915c60078017011d0b3eb0a82ce8a2b37ec72c42cfabfa1a34167851508fb172c2dc85ea859f095c526804f0a2a4e4406b80bf0c8e4a9416790cb06061b142f5831f0b1a164423e451f9ebe418474182231f8511f6a6d8f3d0e7a11f45c38d591ca640fa23ec00b207e147c81f87370e5e1c641a495470a7218bc39e84f72a4204442ac8f5708fa2e9487a83d9221911f62ea847d2a5a15c49274515809e0fec717804f010e021452692a5059e432c18186bd07ea0c7c2f380d501ae095c9c885151ebe45a228ac7370e5e1c641b883492a8e145481f8f57ab9e3d5c11282311bbe136c71b45158a7218bc962927d0a2a147e28f8e528a2b1cf427b8515170e065420080a4a58b44fc88084db1e6544be3d487da9bf737ec89752c18bf6106a876d2c1085a10fc87652c19cd2109c73d5169a26243d426d8f268a3f1d143a180ef2b72147c99d4dfb846608a41178dfaa25f3d1470082251c493d161188f44a1e32c2424a8b02974b12642488485174929365269604a03b004400c808e92f7122c4bd4f3d80ba527a526c04f27b62932791c5cb0c952f4e1e29326949b17cc2e5804f07ea29342da862708ae1c3c38a855f2c42560c5e94e53a2b6487c26884b71e5d2f4e32580bf009e035c9c8901d05c254cc7058e52949b1cbc39b8a4d14fb1a3438d4a4d809e021c0428f3d0be6181c181806b06920dc41ba871105620b1c2da83f507f6189c06a80d704ae11741d28401149a29f42b784cb099243da5c2cf2321e2136c8954a7d94fa3c8c26c912a94fb0e9432485f30c4e56043038a7d17a62e14ad788c324ce259a5c2c7450e6e1d0c99180a1170a069c1c8811125992f4e2a78a0894fb1924ac087370c5e3f9c5c293232b5e2254a91895a949b1cdc317873d22d249f4ad7920f264619f4adc8515225e3c9426d90f28a2b1cf427884a30c925604317927d17a64b042848a5b1412293453e8391027a1452960d5811fce14242458a54a4fb560493e95990a12229a93ec509112945a687f8f3109b644f286ad21108b9407601f953e88e3174c23894bc88fb11f480e4f3dac0a38be1fe804e9c1738547178f3d044e382c2618e129c5f08b41108e2f098638da82bc2232065410e2d9803d25a9398e2638e629c2b3854110822d1c4d394e86a8e5320862994818c22320613a9675296091d593a9626184db1d49410e26184db1df9397e72f8495208540fe82b903ea00f401c91142cf8e6e1cbc1679538809f196c02750619ebe412a80ecab9157a120455b4ff78e9e49f4a8c45d5ac0e57ec0da868883eb17540fa4fe79fee56b27efc4fd14f12d565aa830f14b52dde7f38d8303fa3dd2344c74f24fa15e2027c04f0d1229162e5864f8b7617aa027c64f0d12013c39b872f148a1a34aee87190e2e13ec1a485392bd6095c3248b772be5288e39787370d1a1c5c39e8a22948b193c12b86490e5e1cdc027868d0e2e14e4aee84fb0e320d243448fdf29c64e447af8a449fbf48fc57b4a458c9e095c05f8649272257ac02792c12445288e2ac8a228c9f013c327868d0e6e1cbc38c8a4527221b14163830322d12ddea71923f16ed2916027864f254a14e418186890d8a095c9c88649148a3ec482b83e91ebd29165828b09091629127afcebf044a4b1275fce0904563d72522c85715ed210e1168e348c9f1a2402787370e5e57ac12b93910c9202fc06c81a90d1a1c64163864f0d8a3f7a327c7370e5e1a3438c8349060618bc32784fb1ebe5352344d01d20c2013c93881c91086095c34482d306ea0dc41a4864929961cf4af582fb27fa14e49028ebf0e6e577428685e722d613ec907800f0cfa12b428d855929c248fc5228b7f21ce2d42a70caed0c222ba650b8af9061a2ba280ed061009e49c40e4884304ae1a2416983490c924e449fe853929963afc39b873d0b7645ac907800f2bba143433e84fb095a156480e8e43254708ac81350619d7e210c1ea828501961cf4aca95eb27220bfc83095dd07ee0fc495194e12a0635141158d0eaa0707ec688c2311a2153860ff8201287f3cec9e7c22b1bf14a8e57686111f624a8cad295d12b9941861ea828520c24a5e6a382311a2941868038a471fb608ac70b50079ea608ac6ff4ebfa7224f3c02781c924e2210ca1f94cb04ae1a2416995eb240a0f54a7090611d7e07fc6d88d4109b6376275fd0071d7e136c80f50619c9242dc6c9902d1fe6427c7789061218e00ac0e2809500a20e6c21f80db0b5e4a5aa70d3cf009e0724938884304ae1a2416980bf0c9257ac90283d501964b0472490b71b263fcc84f90c700a210fcaec54cb8e6e1cbc1609544a79f4f3c9c8c24704ad35966b28f85272235526b2d4cb272207ec6b254cb9b2607f47f953cf9086013c12b80bf0c9257ac9e4922327224b0606c81a925814e4610081ff1e99488e9118f84a5831cf4aca82ff009e1cdc397862f0d1a577438c84fb069258c2911ce49044640b28b4c7370e5e013c38c834920ae3ec4af592229eaf3d5c8b451e78462) (q (ReplayFast.packedGroup 6 0x2dc4f645198af24c2428c52818db64a02979cc0d28e631628ecc5890b2a1a4a88ec49f25e543ae115902ea12b085c04d956ca083583cb084e419c823a4c735843d1d0940e6aeb8bb492af25644ab8026841f110c2208e6881bf037c1074e419c8210fc22591309c83442422290f69c6b1754afe4d09aa2e069a683cd071c7e390c2138e409a0f341c84b842d2129341e21f90ea99fb38441108e3499eb1174a898464979b10f45e64ce5846637fa5b9c363069a2dca66cc43f08963f0a666d1d9088a10f47324ccb999640e488a84391cfd332e8948e8b085a447265ec59d0b1e188a656d22d04a1325e0e694e298ff4c9c8fc927c98ef1a7c17e4c43a60a05d25f4d5cf20823e9c1118e6883472fa40d18c43046231dc9bf8ccc950709ec1c5838d1505314e148815b1521068e0d18191071e3d4412a4bcd8752214421f843b1d1d037606e8c530b7631fc6658bcd03b131fe06e920518a530b69ed80d8979b03746298bcd1a120b5c9f28c2d098a33d2635c04929e5300e2b5856d07da57aa5e6c4db098658ec61640dd980603741188223045a2f346834c0985aa024a5e6cc7f197a17e432f92f881bb037463f8223180509ae213959129690376684941719ca58e467e8c030462025c683963d0bf20ab401c80dd2c6616c40e0826b0f2a07545e68c6b181200542374bcd83fa07ec5e68cad0cbe0fec9c8825684d7505c672839f0f721d6c135884518d601540288cd884d70c8c195826b192d58f626d8ccaac774fa467a4cfd9a1230b4b1d85f90b6a197c313941719fa1172b1dcd070462300a67ed3e918c233d425c8cfcac731ce43988cbd0e3608bc68396378bf258c62da865f0c49037606e80db2c6158ce33386652c63325ca018cf4ac5f1254ac746f18e9a183c37888548def1d2c37b4ed9ac5e3b7c2618ed8ac5f136c2629078ac5b16fc636562ba3f203242ed51b9a29e46e4ad652578a7647dc98492568a87150c92b5629871e191c3a34153857a46520a7c153029d589e8b8800b278d58860238106ac27584c23c561d82aa1b841a143b18b860ec2b0dc3ed0761053e0a78026ac2f1a7427852db8d3a54da1cad2db0729585634e84f4ac27067427c56098daa14dab03c63d2ab14b260aa92c88db31b6436e85a6ac0b18f43d3560187ee4adaafec0c108f157ee0239170abd7173c1e553ff8b9e2f6a61ac24323f1204640887f287e70fcc61a42bf857e4ffa352c6a10d49203e40787faabd3005c08355e782e60aec04955e3807e4ed2aefc0cb0c9a097aaeec05b08dd57662b88106aba7005c91055d18082023aae6c0470b7e11543f755c9805601f2ae1c455237d4cc6318854f09164cc2ac7c74f0af14cceac79333091a2e32ad7c6850d165212ad5c38d0d3e1d1a602c0a31809176e03385daab4b178c2ee85a6aab726fc0398a0caa8f28ac03889d48bb7176c1e7554593de01c4534553f80ee01d44d4532b86664caaa95c67504f94e1e22c93868ce719dc33987469f4312fc7d04fc989863f224f2c2c5021119ae52f89e500e22c0a0d5c66d0cd61d1a0b2c1ab06da02a40b2525d8dae0d1a655c0b924b932a66558ca9034d4bb63a881bb09324bb234dc69b0d32169a378c7270de11e2618b8788a38f1a741e291c7033a11e23bfc1b700e21dfc068478980e24d343c49286a9c31924a708476a65b06c499654f58f1256b29c9c5e12725453e3a7914ea727179c8e6538b8eaa1c5a90cc3c5267d453e0dc849f0af53d46a5b80d889df4774a3f84ef0abe187c23285b9271537f66ed82991bf93206a7a8f5097af06f4a6086698e2a05da277c1bd01824774a3f805d2a560e8c31e87a70ada1d5c32f85cf17b619a490c84ef0b6e1a748c5884723de1b5400f842089df06f464084ef02ee2f5c38b4c81a9821c645ebc6d3229d13be381816b0e8e13bc0d34669a96e010c39d939317ae19a438b871902e607a4a9f8231190154fe11181e88cd34e4c0cf81990e821aec34284f52a7e15743348176aa7f15c42584bd798722f5c1158c548cd319a4118953d84463202a9cc1bd01b154ae06091dd037a0fd406c423983a608e2276c1e305d1020e276806507a1020634e84f68003020c0008080aa330dbc9a155158b7245c2a89c5f7084554162eb8746aa0716fc8b854f38b8e45c2a72d15d0daa4c0438b54e38396094224ec49d091e2ceaa70d21104a14ba69748300a9ab01841e654cb8cde12aaa4fd49f165e0d8c5a0549f86b60da45be53fd8b12164c31249ed891e27b29fbc3cb07a201843d353cb80ba02323c7c1ab06da02a43c752f78bea1892405c5e30bba47323dbd2f525ee202c3db423f847e4cd242ac75110aa0e4a9e1c45527854e462da865f0bd617442c990cb0c4e1894048838f01aa09449c891eb282e4dc422e53918dae536c10e536d8b9e0fd42f5533b8bea47aa998c74f27ed2fe65fc94c10acd4bfe3a7874b17154b56016936ca59b181cae452838d464a0a254c6a109514a9636a952aa4fb1aa4a8951f98bb65392876c3732661288e2b693ca8e870e3c97f42cf80ba53ca027c2cf009e5772348d4a50bab192431e8256809f013c06b80d521da175416787450e86536c80e85710b9652dc32d85eb04ae16342c786491e7a288c0ca93190d2204842875169a3f2546a511c7370e5e1a3438b95470e8a1d0c39e81a71446) (ReplayFast.packedGroup 6 0x183c9b5478f8b1e165c2f545578a9e14ec236c861264a21e2235cd171a26343a193c3a5074e4ee2067c631252902ae067863f015505962ab8896819f033c4cf895d064e11ac436816512b2120c055801b00260e8c2f4895511b6023403a8db488a314341c2c69d2a690c9e3c7853910da267c4ae816512b2120c0dc838512da1d2c2bc881f074e0e9422889652592251405580b7064e4b1c236896107761c962f4895488db1a543c7853910da267c4ae816512b2120c0dc838512da1d2c2bc88230f0a0e8c1d38bb52a6a24d444b850d089f25549d288da870b0e9c1d2845112ca4b244a283850ad21e3c29c886d0372267c4ae816512b2120c05580b7071e1d5c8ae86d5116e1d1c09e95ab0d3a24d44b084fd022e47d42ba40cf8f1e14e443681b9133e25740b28959090602dc1d283a71002200c22780cf0e4a11b4402881f0aea12dc73a40cf90da267c4ae816512b2120c3c785390372200c0678578900721b40b280ad12b111463c7853910da06e44cf895d02ca256424180b7080622fc3038801015a1142400c80110062014412940508d922fe4cf895d02ca2564201886d004216741d083a511b649c40568fbb1cf6074c11782250c26248c7278e2b26e625b23c7c99f12ba0594436895909060e9488b8965264a51e445b416581560e941d0878f10da267c4ae848d02ca116a067c8250efa033a0b2c1b907420e9c303861f12da1d2c45f88211062059445b932512ca14fc36586ef21e6130c89141658aaa059245fd2e726be34ca3c7c99f12ba21b4055848d037202dc29c87810c3e25b43a58579104a1df445f886c82cb06e43a585791042473c1d283a706da05943c79245027225943648536917f22fc068478187420e9422f448f89e62582055c99f12ba25a4318886d091e02dc055896d0e9222fc8a88780815721b445f8969133e257424780b7015545460d88896815702ac4b281b901a21df4412853b23e502ae1d283a7254a1b5445b852f0a7215644ac80ab22c9267e324899e9b9b25143658dafa5922592699c965264a22da4cfc3a3074a032423d48bf90da225c03888da917722ec45f899f0a0e0f5400d83a100260e8c287808f2afd267e1d183a70d3a454427c498387460e9431e847a919344cc87f84c3227922fe99283a1074a152c2a6853b130655544cf48bb87420e9445f854b0a9a22ecaaa88c8917f0e8c0128013020e34cc8ee88bf090a0e8487983a71e4a13148914d3390fe0f5400d83a10026218404580731b9a34cc6d784c51a7d34ce26084bd1a6537361d083a71a76373426b8daaa64b052c99256518e6e11eab27c63d08e54b4e06792d325e953fe1368c76902b1a7c17d85d10239138608a8785102a229426084e0a98b53fc1714fbba98a3eeab26d4a102ed592e007800d02d6055ab24cf011f2e0ab486d5647ac8e0aa43345647ac8e3ab41498e98ac8f0a441558f72ac8b1d1c2938bfcac871c2437f8746ac83115c3d3563f89162c1292dc1af0a82496ab1ecf29098a4492922c555035e4912b1dc5d70d3a2f6a572c31306122b9286cc5f30bea1d1a37bc6810a121bda54cc2a30536436237bc54d0ded282654c8a0901fe28d2b1cc51b0ac958ce2468b14ac2303c48c755cf82365852ac8c66f096155b6342868b0b4d545e24b89daa19b4c5c8668ef5099e3c0a866c4d109a64332a79d09909724282a56cf1309963c3a89fd13f1e66133c79c513f89a2136c89f54258bae1a741e953b3887e00dc1d653ad8d3e0c029c6c0c10176107a88ad115084e10cc73f5115a22a10fc73b4c6d88ae31b29bdc48d14ed4dde0609604a62b06bc2a08578a4eb3944875d0571f1d340e354931499ff146caeb4cfb878a57f2678d0c721d6392a65cc2cd05824652649c12f272d31f602881ff26f5314e2ff85210841313e2f1869a9853028c301821a97fb19cc2584b2d8cde2a0e28d84b08e770a5c15482ad1da919a63348295054e4192334cf03051e3b7a192c58b0b361a4a132cbfd04ca33fc541866884cb0c9413281a30e7607746274a8f965a0d3459b4325864a313c541c265240a068a192c325197208bc1108cf119fd1cee9bf8c7d04462ff2192c325189e2ff439d8cff26fe088c63e473b97fa0c94334c231189d0c96399874105a60b14363426599f64ddc614866904ca0b4c26d8d0284cb1cec649937718522ff41328cff26fe31f41c5819103320e3c65c817502b60c945418a8e8cd34ddc67d83a90cd2324c9d69275243e340a334c26519fe4ddc3348cb926fe31f41928c528cd30e2c0c8819906ee19a41bc4c53a6ee30a45fe838b0322066465c817518a54dde5fe826519fe33ec9bf8c7d25de089c65c4cfb97fa099467f937f18fa088c6274cf1a6fe31f239dd27519e21cec2618d028e7749d4678838b284a1314614426584ca31f41158bfc84cb099465c823317f909961c7838b271a52b4681826518521cec9d9871309ae33ea39dd4ad1a060e3c1c5938d17fa09940c8819902ee1c4c118837905a6313a132d4ad1a061cec0cc82650a6a33ec9bb84bd19e152b6a568c4f04622ff2a56cbfd09b630a426a8cfb098633c407394ad046632e2a71ce6f07ae3992a13c6750505502612481f68caf0304aca8656a80f16f4a135391a812501a8abd15709b213347e951579fae134c7e745498e9a04fc2a4915693db))))) (q (q (q (ReplayFast.packedGroup 6 0x21a405c9583125102d605980210b3a0e8c1d280b5016e23e448694ff04da08f2099c86b0606061409988cb0166260c05c88e4847b065423d873725750616010891d125e21f405c94ff04da265c0ca823d0a8d04ce4358303004204cc0c2892d123253fc13680b9032a151c4c9823d8e4a1cdc126834682671a7c059838507460e944338869026648fc05c834910ee5944ab2418590d606141d383a525920c0c1c2823d122a1dec29f926d103e205c92a423d8172123c31983a7074a4b241c294ff04da06542a381e102ca263c29f926d247e207c1a487af067e082411e486b87460e9447e80b5017221acac1893c90a71a7c17f48038936200a426c74b0aed01fe018807e906f1cd438d482d86a248fa415ce611033206473e44e3894a138a404c74b06c649b492088089033130c74248079056564a402c48b019d200e438848d093e25cc39d897c8e4b0e8c1d28724900321740b288a08ff33a5c76182971da11f9e81487c5844639123dbc11511491e06450811513151dee1d183a711fa2ed4488474987460e9c4748bb511a51ca6a7984cf096e42f2392c0c108f50e1627e84fb070a16842c7859d0b2e142445147239f0e40bc1118e4a8ddf1d341c9468183361d1a2d2c2311f2515e638a96308aeb00842ce821b24e240fa2b9c5b32a21151e34f82fa8a870f5c23493b30ff22f8228bc149067d12066ac848121d210dc7324513a0be0a5c860448f82ca24a2240c42f089239da1a5c8e9077623920efc3a1074636dc0ef957d0b1e0e842cb83a50bd6197c22f911512dd077e0ef957d074236b446f8481213608041a54481863e237c1d085a5200607f41a5d2711f45077eabe83a1124a077c1a584811f450d2eabe848f124a0d2cabe889b062a237a1a5c3a703be3f1c26181df074e3f1c1d28fb7124a145c056834b2866144c401451783be0e9c7e38925015a131415787bf0fb64cd2247d57d124a12060e988de83bf163c00981de80ff1f9c03f446d8e6a1cac363444f8eaa566a201c5c90f890e2679a84c5226d0c9e39a871882870f6c73641338a72155429f846c815b02b4099896d004a006c01083a100260e940b2895d0286255c193825d116e06bc240845e84bb097401083a10abe33d2193c13312da006c0098025004202b40b2814312ae09741d0853919e909762ac832682cb0e8c1d2958282871094099896d0156240c1c483a712ba558c05c814312ca45741938187116e14e409c81af02ca15d440f87650f02258408a889682cb04cc4b68187032a0e8c1d384fb09fa123a0a1c4252ac62574099896d0156240c29e840325a2050c4038805128a206440f8165116e4bec10487b682cb47243919314815b02ac12e813312da009400d80210742004c1d280ad12ae187c22f40ad815a05920c3c3a5074e58220bfc4fb1ca502b6436817f037202ac48183a5074e02b497592d30ef6082c402894525a236ba0bfc49f091a25a40b2c73b12b904ce099860707420e9422f861312b104ce09988b7030e4c944b2853f100205943a587490156240c1c4844f0e5220b48db87d5109a15e42b986ef02fe12e428b444f826622dc0c3932512ca14fc400854712d21d2c3a48695106e15cc41088310dea0d2445d8724830f061c0b2854712d21d2c09988b70e9202ac481838907460e9c29c855b12ca214c3778681124621e4411881f0f0a205c416854312c22ed42f48935089e225a2a1c0ab0d2e150c49a8945063e09b440a48798a721d243a588530dde20041d083a70ae6133c25c90ee90a714e440081650e961d2405589030712214c42691b7105a15cc34a883789f613f4a9a89609003151c4b4873b12ba1214392418792b2151c4b48133116e061c9928965074a1cec88b895c830f1b940c385110ac1061e4b280ab120604cc45b83a5074e2fc439b83a308e6257431b92c9128a02ac4ac85510e96240c1ab81868a8f1b94055890307460e941d3864d10f214e440085472b06257441b8959197a44644b292c910b6251241bc8790a7220042a380ab120618cc3a58133116e1d242ad89650ca61a247fb883d106e05fc3ea8831260521e63268133116e1b9499289650a7e20042a383a1074a44b422e8cbc8a8f0e8c1d2848b0a8d200605589030c6621b40dc849f0d111e061d183a7176a24d408988968e930e941d386cd1b990596055890307460e94317863708e62572099c555035e1d2c1d283a702664b244a2813d06b21d244b084fd0aee20848e781648e930e9c1d292c9128a04f41d1869d2a5e13e4a9a8897033a143407d847b12aa49644ae41338aaa06bc0ac86e5004a0e8400983a3074e25942b2874912c22ed434e89352a6a225c083811309f6143407d8f171e1e25541eb83db02651d262aa81af0e9613f494793090aed1cee1d183a52c9d151eac1895c8903181c30f89690c62118e24586888157118c45b899f12ba02ac129933112d1118e055825308c625b44b4899f12ba163c2ce8625074a0e9c24092c912ca1e044ac860f074a4462240c96d12d21d24318894506ae1cec4ac84812906151c41b896510624c9429c88008e7716742c786250f01118e05583a5254a25944cf895d04a625a439d846312b2184488c473b8b1e16741d083a50c4e157c22e446387420e942af84628cd31cec33448618a064b5a401c3a5074e251c96489789003) (ReplayFast.packedGroup 6 0x3d8c1c3c6cf0ab2244a1c2c1ad069e1b34972822b25bd0e0e32182508697141c97642e9836a14242bd42758026202c90341ed81f603f454b413382664d720c4c275068d05060f6858104cd049633383db0b9216bc018839b00a2070c14682e708061e943d187a10fea1dc43f587630b0e50849cb807d075a51d41338635080a120c05b812d024a05040c4425d89ca4aba012c1bb091618c401241df8a061eda0dbc24304ad06c651a860f146d05fe35686b70e8d04de90f915b02fe0e2208bcdb7026e045c1f183d91b69061e32f8f5682cb0d7c564413980261b6c36f95a4826f045c6d283dd1b51045e1f083e907ce4372056c4cf097243ea055c4cb099212d487e408d839e073437083468117155437a40258ea24fca010c5b50c45006e9568174802702b408b801b0156114404681b50026022c1c283a1074e0094943802109161f6c0b287850f021aecb0788a4826b06cca7a88a4822f1b1400d40d19ef23dec2348f7c8157163c2cb917900250236009808d1002122c01280ac811b004c1c2847a8043004c0458385286646e42ab401b8026193412b858f002619342ce801b0c4e0e1404583a1074a02ac3bd845c80370e1400983a1074a006c4cf80ab1996117c4c0848b0049006e1c285748027045c2f48117011a03440108137015a04e400d8013011e04d209cc3a3127221c48ee825312e6241c05c863703c609043d787d71051045e3c7813712820344010808b070a11444cc88a90d2e045c9a687830f0a1f043ed82e903c6246441480aa811b02342f48139011a0e1422880d10042022c4cc88a90d2e045c3c4934d01561e0c48c87c109d904e604681370bd22502046c021011a02b406581b6811b0084009801b0196023409ac38503be022c1d083a30d8a1682068c021026e23c4469813510ca0d2c46f80d109120e0a068c8df1106022c1c28113265a06c43c3877d01a2470c059898311c904d61c3808b070a0e8c8ee825311ca232c05c813508a223a444181150d2e4d340da87830f0a204c3b2882309c604e4a9388ed030e23d209ac3a323ba23941c2801b0026023c0ef86c50e4900960458385077500861c2806b011600841a5845b0bd200944c3854b286602b2012c5e911520e140ef81b508a204dc5b18165011600941d08013074e1aec362960f208204d4083878504ba208ca9389a288b717a4454807110f50d2e2f488f0804304dc1a5845b0f1e008439d808b07420f6c1ef90968043006c2cb81f904a6022c010859d11be24e448381e324e2086c79f865f2c19116e1c2806b0ca90d2e22d88830d96226a09bc13700260e1400d834b011e195636281de88b7116c438807111bd116e03b807310c90d2e2f4834a87771d4c403434b826e02b418f83a3074e2ed44548999125a0454045838501fa5474943413787460e9c5da808b070a02b409b88a9133204543a99433249e14e429d88c5264a267209bc0ad08b60eec429926f133e48cc1d183a7176a17a41a581370caa01dc365c07510b9195604583a1074616866c286cb1b0d04de44d8977022a04da1ddd23307460e9c5da808b0b42163c2ce8597022206744c185e9069604dc451885d1142226c03a83ba826f06cc09b807700e221c209bc08b070a0e841d183a51b0a361c6c481370f0e1df4365897308d2470c438434ba466022c1d1888310ca237c1a586f288b717a41d183a7176a02b4009801b011e49c48ee808b070a00842ce83a1074a094c32f821b24de19543a488df1aca57cc7f4843d12de116c3bdc53928651d261d0873b07b63fa41a5473b81160e841d1909307ca428a2abc5390aad1c9604583a3074a361c6c484691b151bce0398d8687770eec6c346cb87ae362a32ad5c71b2502d62f4808e81171954365808b015a06ec05a838507420e94ad0923f090a124429c873b2aaa2602045c0ad01160d841ad834d0de60c2c44146f38d96022c44986d710fe222caa5888e8d97022c45580ad070a0d8c80a448f8376123a32ac0b507aa1e3a1c1c73b11c906de43881b7070a200c3a9857b070620944b9877d133e1f8c48340b5816a022c44d85e901160e1442e88a908f7453c24f874f104a47ec4198887133e4a3445040b5815a022c44d81650bd2022c1c288a111521d4c0dd848b0ca9022e0458385016a077c1d183a708f62ed4287447b88f602b2319c5e904ad123e24c95a0816b006c009808f011717a493880b50042167410e83a301160e94ac183850b1e0e8424786270c4a117412e8539015a0c5c926448f87420e947ab845f130e2604245851e811748cc1c281df0116143405a8385074e02b418b88d711d249ac92b88af11da4c948ae8539105a23d223dc30d062e234a1c1c0b7091a48c4aab408b84aa006c009808b0746267c055830d062e486c3a4886511be12241dd80731b6909367d893c8847b567c9ae41858e6e1c6a05ac0ad061a0c5c05a88d28267458c3f140b5815a0c4c18b88cf016a02b418b81b3060609b4a7f81110d3e559c1d38383074a4b241c288ed11ea1d34365918d0a7e22bc1b7927105b60d8c33f86f2816b02b41898317061a02d44cf8133016e2392099c0ad061a0c5c46980ad061a0c5c18980b5133e0c0c099921b10ca094c34f956711ea23c431883850c1e548a099c0ad062e0c4c46740b5874a0c0c1d1886b0d3e02d4099956711f2)) (q (ReplayFast.packedGroup 6 0x234468188e68a2f082c2cb4241a66a475412044838a82472222dc45b08f6073c0e6833f24a6022c10588b306c2250a22dc1cf039a0cfc929845b1286152423d445b88b60d5423dc08b0476095c0e681c90cbe145222dc47b0116120c0e781cd067e494c04581c90b22072c2cc88b50a924cd494f8c751fba3d543eb88c10f5e1b5445692f503f6116c45e90231ad647741fa8a2288f711ec28b88b48b2f07240e688431ec9145e19f808b047607240e683550a2a389405480af10e6187c12c447b839e073419f9253011608ec0e485490a2a389412d861f206611ec05480af10e511ee45c849710bd0cfe19f8597039e07341b1836d08f6145c45a4597839e07344b5833f069a0d844a88517118d163e0dd81b51129161e045823b04a9155e28494328927022c241c23b04ad116e0e481cb039a3f740fe8f54867f07242cf81cd2c6214520efc1ff1e9104f618f808d839e072c2a3408b811604f404681df0aae123443141df83be094c471848b11dd023609e808b03920734241886304a602fc64b88d911de18bc39b81bb011a23541a68f5f0f150236046833f08b623ac1a488ad0a8246ea241c483027a2362241c483011604f4aef84928af7032c12f44938aae02dc4778753039207341a691bb25b2238428f861f0a9a23ca241c13d0116120c045813d0926155c0e781cb039a4cd43ef91b70af618fc46a8251011a065c475925d28f623ca2bdc13d11dd155e0ef88e289271d4c0ef81cf090646ec99a9487129602344c685410a7e22f4876899489070d2419f88d4870b07240e68227045a3d7209ec13d039a0e1432f81c90a3d0e16045813d04a6077c1c28875090a17a443743858116077c1c2813c88a349741bb4385893612342f48970827b04f41c2808b03be11444bf848b1309114604581df092a11fc4c842af912a140c4af41ad9eda3df41458ea2827b097c04585910b3e06b409e862509060abc4b389a12682229a157c08b09060abc228808b017e325c31781df0c1e25ac4ca8493118d114604580bf08a1120e1a48556855f02fc24182af0aaf155c2ad8a4c890702341be8451837a156c06c937108c90abe0e481cd1cb104f60d6808d011602fc64b87370e5e077c0e4804f0ab2114423286070906155c1bb871b0cfe04f44ad89671242074c11cc48b1f1d04f60458557017e325c39e81cf039608e409e830306220c2c17d891e827b022c2ab80bf192e18bc0ef93ef10aa1f6c3ee87bf106604f4245892703a60aba09ec08b03be04f445e892701f2227a11cc1c9118624ac99a81d306221f6c3ec8f950f7e1eb4157815d0471120e2ac808b017e325c02784828aeb567494c93ee88a306b42ac808b017e325c027808d0e6e1cbc228871d06ee120e0de814b0b0d11460d68559011602fc64b804f011a1cdc39784550a6a4ac4956837707f64de438d41ad811602fc64b87370c5e077c0e485910b3e07342bd81ad037a116c228894312b6259c4b1874f0916194c28f88350c4a1f3c027855f12420d4c1318587090624ca228c08b017e15ec0d681bd01b2007c0ef85910022114429c857519e9161e0118011292d116e0e781cd1e85114604580bf192e18bc2bd845108b606ecacc445b8116077c1a4833f08b6118e0dd846288a3022c2c38349067e11422c3c99b266a1f7c8db91f7114d06b604580bf192e18bc2ab858f0b0e165c0d685a113364cd496e87df13421e340279201125516860d6808b017e325c2cec62f2b31165e04581df117a230c24591ba8b1f022c0ef895b12ce22d44b1848b0a8206bc34445878a9e14ec460457b8c0e007c2cf808b03be108c22f8461017e325c0e481cd0af603640de84050aca013c1bb8dfa8af71644008857587f645c22abc349067e152445a8355128515261a68361116513b60e481cd0499138e0e781cb039a06340c792e88907073c0e581cd032a065c9744405839e07340c5818f080a0d1a23dc96b06ae250a22dc34d129511464b3834d129d0cfe0e781cd067e0d040cb84058e6e325a1d3c5910b3217aa1d2c0110b2245c21d0ce171bfe07f468a4387833a09421c2c1c90b22167c0e686270a3d0ca618b877e83bf03243248c968117022c458890124ce1424442408b8116221209ec63109162d7a045c08b080a0dd447b83870652240409e83910fb61e140e781cb0ea6142407e81df289a243c0898384871302341be413d920206cc442408b87124e9c1c485910b3e4ebc1d288b10a9e073c2cf808b1236554c47f89010ea60e94458813d2b89022e1948901266a1f644188753074a22c41c48607039e07341d08555011604f43648340874b0e941d384058652246c480934111090e9e12a838904ae187c277890908fe242a1d2c3290392073487583291ca10e8e82b8e5087430ca4480874d0a92244c04688ff0aaa57121c4c1cd0652072428a432992020d341b1835b11fe246c19488f6870f24041898884870b340c47d408d82aa0232194c1cf039a0dc4929413d91fe22c409e891b256a1f5c3e78384827b23fc458834f266a46ec91f87df0fae1e343e7926107120ca448b861f02790ca624584991216241444280f90a0623dc487804f19f504f647f88b1027a008c0e481cd0a2a0ddc027832904463f5462a8c570ab21c343898bfd1f950ca60e69055070e0ca21c4c13d0392073411582310652) (q (ReplayFast.packedGroup 6 0x10a443a887a885315a4214887d10e2220c43f810910f215ac2b493e92806532c979487f90d214e439c8731246e21fc38b93e522de31342608c0c910714ec0e98b0c90ff064c0cd928902ed21f629d8b4690f710a42b4887090f3313425e8c4490ef13f42848a6c90eb14e439c873106ea29f2439c53b174d21c62a6887090df21bc564853f158921c629d8ba890df15042aa8ba890db33e41568c4c90d721ac6198c0d052e3052435d473193a0a5462c4869885215a4226c54f0a762b12221c59b0b1a189a214c44d088610dc2148bf6889b4f64226444399be110c5f948678cca199c663940319111136a058867199e11345f54867888e112460346458e7a1cbc322864110cb20d43634863ab0e2ab2430d3d114020d4450141538592054a42fcf71055a3b7242ecdf5055a384230ece930446416230bc6170c3a163a42ac569009e1a343aa86d50e2e1d1c421c6190c421a6a420c4fb1082122c27e961514f1210627d84fd2c2a29d241ac68f0d0e163a416c5e9172e140c53046a18d42046c2794829855a3b4a412c6d529d5208e34e86c6902f08ac7ec481380322382405c55b02964582403c4fd1679200e2da862480cb0194a4e48018bce17842c747eb82aa1b8429984af06851f8e2a8962e8f871dfc0bb4557a602457458c8afd0d1a2b7429d8a1b0626155a3e0cf9905323daa3dfc36123751ede2a794328f63142418994b88f4b47e423b85da8a3304fc0d785188d4313c499386a104fd1e8e9cf83be8f43374c88083e522511e3e00c88d88f171b5438c4789808e2c8a3c3c5d1039616dc35a918b035618042c7402d805a2a722e9c5d32a09004e009956c8f07004c62746d980261b62352c0130d49053e009814e8f03004c621477f80264c123bec01327251dee009880a8d37004c34d476580264b2a3b1c0132b5d1d2600995a48e77004ca4247258026453237ac01328ad1bce009936084df004c13746ef8026483a367c013260d1b3600993188d97004c928468180262102319c01323dd18b600991d682fb004c0be45a7802647322d1c01322bd1666009862c804f004c013458f8026169a276c45727ad0e166fe8e12804704543a988608023008c008810a855f0fc42f5413d92f625c205ac5ab22f90066045823b18c6006405a808d0116072c0e686cf0d9a074cb0681e3123d0066045823b09da095c157801903c60e1409e888d0bd2142c49b438583920734362903e8033006427681c90396073479d93cf1e990abe00c84ed0392072c1578f3f011a1a041c2831711190abe045801909da078c157858f0d02223418b86cc8b1f022c11d81cf039616640e686ca855f022c0f1823b04aa006427681cf0396163c68182f92b2a022c11d825504ae0904157458f811607240e686811262223410583171ea5006600c84ed811608ec6314019803200442c784ed011e022c11d86328b1f072c0e681fd23ce3f8c1118e20855f0cfc1a4808b003207242cc81cd0cbe163c81f813d055e168c0f1830b07221f6c3eb85e90f861ebc1e8935b195647744c440b5811608ec05a82548d9f1b3c4468315123d1b3e18783071111168e4468503127d02d6045823b0b4602d412b45a38026022c11d833f04ae168c0e7859103960c841bb83810d3e46d418081a123391b360e481cd200d1b2e17c811d032a1cd41a34385811607240e581cd03c60c2c1c24681811607240e581cd126622540f1830f070b583479f40b9870a117a05ac0b90022006405a445b83321a0205cc5e9017108fe0e781cb275902e611f80b908b51ade1b186ee815b132c05645438b56150a356c0c12c811a5e1a496468cab06ec8dc4653a9364cca31ac50d238d06260a681888c470c7ca7f45978b72586a2a4c4552c59145e2df938689df1d4c97f40c5802608ec04580c4892718c4a9140d38936034a23dc4d31d21116e0e581cf08b61b142a381c90b3e0734a3f963109da35948f3847b090a01dc44f447b811607240e58b4f23b624da22dc599003207242cf81cd28fe56541e79631010240fc27683e91132140c4ba438588ca156c211424180320044a80423f817207242cf81cd2c62147a05cc08b047e082c2c384ef039e43b419f83490116072c4a1894b037618dc05c824103c624c4681894d070a56842818890870b073c87684ef0b46008c00f859f0c6a157c30f838508c108fe045823b04aa0cfc2778375047e022c0e481cb039a074c79d81e309de06f43ab833f0692022c2d181cf004600640e4801f0b3e072c2cc81cd08b624cc4ad8d0325ea0f4c3d88f590f5a08dc303851f08d23d6c1c2c3850845116e0e790ed067e0d2404585a30046072c99a82350fae1f643d787ad25ea08dc4a5897f1276181c94f855f1a0626348ae814b29ca593211fc33f0692022c490823f124d0cfe19f847a870b48848ae433f8b0e116c19f80190022124c1c2855f26ce023c9564385892607240e68dfb08b60cfc1c28587039e494c28b84ef12a60d3431a4517811616442cf86270a2e1522249c08b0c46116c19f83850b0e073c0e69253092613bc31a820b0cbe165a31ac94b08fe2522311c45b067e161c00f855f26ce052c956862307f633d2311c58708b60cfc045823b263a095a2cbc1c9039a37ec2cb4385839207341c2930f1c59168606087a68a93253c24a89488227073c0e58113022a) (ReplayFast.packedGroup 6 0x21b44348885110612e46194885910a0a1a436c8a310d2128c25d886c913f21a444f48a390d234141568c50913f33bc1568c4a850f0a1c434c6bd02190a1e143886918b232fc1168c0a91331b140864869821a226443486c5197521a625c8868913321a414382a911520aa41558c0d051e30ec0728285267121a614384a3189a33e41548cb68947128c9f293e911050a4ea018c9c821b04341428293196221a464f82a9055630fc9048c1690d304341498cb1050e30fc1568885182d155e00e821c852704342b4856b051e32148ef8ca70526305c0cd81a50342064c4514293821a0a3c642842901ba4ef48f28caf187e0a461188be4851f04342ab829305220a3c44c86bd10d2305a44cc8991865155e13082850aae227c0849468913f155c14c810d034a06840c9819b113e32c49f28ca711471aec450c4bb1951227e2ab89e501e6098444f455784c204342ab8885182e279444fc6bd10d5226665881d718b1221621480dd02e6511a2abc10d193e306c2ab888503ae31022abc10d0d7a327a086c10d050f0a14084410d821a0a1c35d855711310a1e0868557060610a406e81a10e7e0a1ca0782fd277a1aec5ff8cbb046634022abc42901ba04349f28557060606842b5873f0ada227c45188a1114e0a6c143940f196e0bfc26f923b1969229e08693e5113e155c45188a1054215ac2b688b12476309c26f8c1e914715b40ff81fb189a2ef426f94c9188d227e2ab8311062a15ac52b410d850a22bc44f80e526220432450cc4d09be50d2086c8af113e03942ab8285085203744508c59053e31040b9810d008e22b2450c2a304022f422abc285085203742ab88af1142316414f9285188122862ab88af05460a6c65f842901ba4f7c68582311815227e44f88a11939155e35d842901ba0c0c14281a10e7e229c17e86710aae03cc4518713277d155e181873f0342229c17e842901ba155c606940f277a310462b823317b1155e2b5856d06061cfc0d088a705fe48ec17e8671050a0a6c9df842901ba4f94142856b0e26228c65d8cb5196e137c2ab8092914f229c9f2856b0ada0a1c458923b249222cc6158c27183e2ee426f812f143522ce45382871162492418193e50ad60a846288c4d286a151426f8a1a916330441508c36914f0c0c142842901ba229c45188af0e2622cc150828911623052459c303114e228c21480dd115e1c4c1428c0d051630ec458c671277d22be4578c59054a3032457c2a1054630ca453c3030e7e06840f082ff050a10a406e8287113e229c63088af05460a6c64e8cbf26524f7c1958d0b044a320a457c287115b4fa462688ab98b222a62618c44914f0c0c39f81a103c20bfc14387310d8d0a1e181842901ba454ca07944f18760a1c62048a5819a2692451c8a3114a305c14d8c1a914b0a841538c9e914730fc606829d188122861518c3a913f0a341448c589137226c18a831114a1226e50a831315ed21d60d281a10326066c43a489998a20a846154897911e2f2c1ef8cea912b477c66a4893807e0412442c885197e0a3c64e48918ba217aa447c3e107ba2f1a446c56b0ada57aa445cbcb177e2f24443c4df234d221614b82a9190d220e2b4856b10d6477c4368c2690ff15ac2b48c8d23be338243cc56b0ad232648ef8cf690c7218c55f487599522f2c0938c2a90d3479461f471d8d7a151460b812f17711516094812b178512d61fb9430885321d443f88690a721ce439884290e3a151426084b50d7630246154871991a323c2348c8a8a8b1ce443f87310a7210a438e887527ca21a42a28cc709ae21c22a2c87527ca21fc43485450e721cc429c84290e3a21c66048c268a8b21d443493e528c22c7c5e48ce917f606940c9856902ba033406c853b137510a6434854510ea4f94214887110f2331c22a8ce119d211a46018cd490f321d49f2887109921aec6794871885221fc30c88750e2221a42a287390336130425a84bd10f2220c007801d10e247940728343043a22146598c45044231e2442cc03000a338c675846919ad220e26084bd10f221a42a28883180658846128c2108d2307a441c4c1097a21fc43a8711196630748f28c45045a2faa43cc87f10ea1c44a0b946318f232cc1138bea90eb21fc29c87390e6215ac2b4856d0e2e21e4a899463003a12b443a8cf9097a334243ac4bf10e921fe434853b0ad2153c2a68ace90f321a443f88790a8a11a4442853b0a9e15a42428aba8a8b220c2a2888690f3339c25f8878910f15a42b6854f1595221644284bf096a12f466e8d0507d6334243ccce127d221e2442c8850996135443c93e919e633541f58cc6910b33e48f68cdc910715a42b6853b159521fe43f8ce927d233bc43cc4d910f121fe25f8cee90f321fc43c4871897e12d425e8c331856001460e486990d221c243fcc33097e13546138c1d07ee519a43cc4cb185521a6434943d085214e42a6853b10f22ec427e887f08ca11846309417207d21fe2b68569175a181c32f8bb3092629fa43ec00d003a042a43dc0d904bd21e69f48869085214e443d84b5097e12f443e8c6110f2334243ecbff1a0a1c448f28d01046248ba43dd3e910d22fec43d8cf3099633e438891e519ee08c4626487ba7d210a429c8c61198e135467c88798e22119243ac4d5198d21c629c8193033605da434c19b0a72064c0bc442990d2)))) (q (q (ReplayFast.packedGroup 6 0x319238ec65f0ac30a446648cc506a2333c25a81a5032615b45f5845f0462194c7a88c44896b0ff4002435197d610a406e9423199e505c1158c7885af16542c685ea85230a4443a42c38b921e4a148c20d0d760a4460e820d199210a406e93e5198e15b400294c91982137ca078cb3033710a406e940f0e7215ac0cd85090ece295c161868d068629ec1a88a4a8523083435d9471199108369b8800483435114234941f0fe5001600281a1178a08345db41a18e3a068418187310e7e1b1c002871d17964f9425b8bc8841b0014106842901ba0a449f1845904622f3a148c71d05ad001600283d528620a42002c291096a4e1425a8291000a068410682010f2e15842b5856d0a1e17a472f8cee8ac304340d0820d040215cc3cc882f0b6615a425a842901ba158437282910ad615b4261850f0bd21a0c72f8663245633a23cbc569096a10a406e85610dca00140d0820d040200bc0868cd110ce16c4347d38903a912d60d0820d040204342129043096a331410681a1040204342129043096a001466885b10d1e03345f5468f821a468caf28053285d12d625a82918e7e068418187310d8e00160d0820d0402043421480dd05221a3c00286bb10da332482184252872224a002c42901ba5064023800511251a3e148820d085203743cb868f27c6116435d88928f2f15ac1ea850f10d91a3e21480dd03420834100810d0326066c2b4868f208610942b085630e2605d2347c2910d763322148c68f09f60a4410681a1025e0c0c21480dd27ca0804017810d0e7e15a43b3844f0ac210948218869180611643cb8c7d19262f741188cda8f2f06841068201005e04343b587972baa30bc25d8cf690d3331c25d8c1c8d1f13ec148820d034204bc2db83030402043421480dd0e7e15a4a078767089e158421290430d1e2fac1168cb28d1f0684181819309f61d9c21480dd0ad21cfc2278565020606942b691710bd20364a788a1927e2269a106c1a10606083421480dd0e7e15a45de888518a204bc4348c0d1106222c3b3844f0d1e159408184b7188a300c8b885e9188e312c26f93f89117221416bc1a106060b5a434c20d110a31440d0830310d212ec6264885841a2ef40d0842901ba06940c9856d110a049c445945b2822311c5ec80d918925034625488b988a1aec26d8c58910b083460688830d76318445544a5819a10fc8be41a183421b140d28193094a03644458885199233ac4368bcb041a314421480dd17fe22346719417284640fa446c0cd111a043421480dd0ada08c4680845927c627c468284690b625794634488d97fe10a406e85690ada11142168d0109da338a442cceb10da2f2c1068c51021a0ea42d983ff077231a444295e4911733ac1068c51034a064c06c856d13ce197c4494885819a2ffa436c3d5111a225c66b44a58342129443686bd17a121b643684d3177121b69f484b9179104fe09f925a894b12944364883989a4fa46064875a8e221d46688c33096e4fa467c4875a8e2133c25c942d183921b6148856b10d713f42848a628f232de42818a508a8b17e42bc429187aa0f841f4888d19a506860d281a10326066c5e1829107aa50c465483e1111a328a148c19303420a440d2856b03361e44a188ca905ae15149f28a63194e2234a214791852206940d0819303361e4465083f7195221a425d8ca690d31cc439f93e50d8d1e462628ca727ca136c6584291834a06840c9819b182e0a443c88ca88feb00bc0fe93628f23305c9f48ca70d76318465884c319410a469f48ca7041a30fc14884b719410a4621480dd28320a44657428f85720422106c20d051e1cfc39886c70e3b15ac28784a58bd206940c9887a85af1cc439f86c6851f08340d281a10326066c9f2828f194e129416b86bb1142305a252c28f041a06940d0819303361aec654876723ca1c72147c6bb0f220a3c9f2820d19e612948f28874894b04342b58569146612945184791851e083416b86bb10ea30ac5e582d31976064c0d2819b02ea2ffc06c8ceb02b62292147c42901ba064c0cd8569051e04bc8f2876705a61a34a2f4767821a15ac251c4fd14610a3e8f293e5179212ec5dc4287832610a406e819b0ad2517a106c109058a0b340eb842901ba1ce43988193033615a40ba820d00924874a2e420d82120b140c981d7033605d436282cd0852037439c87310ad615a409b8565095a1c64007921c83d7500c639410d821a0a1c4f2889910d2228c442888303d612e462c41eb910a07ac2518869041a300c09b420d90d2307c1568cdc83d721a41438285085203740f59285110507ae451886d111e0a1c142842901ba4a140f588a3110e128c43688a7096e137c434810d10d61e443b3820d08d20ef40268053051d0836086842901ba15a42b6820d055a304461087f517c50836434842901ba15a42b6820d19ce1fd600a845308391e464348cd1055a30723b3c89f18490a3e5f1888a841b21a4086828f193a2f8c63841eb850e0a1421480dd250a228c453886d10d221ac0f584bb186507ae143810d050a0ab42d88665177207ac9f58c1083d7014c3fb87670fea07041ce85c903fa1e440f585ed04760834a948c12914f228c251886918b212e462648a3850e10a406e8c51114630ac9ef88939a0208c45ff486d850e0a3c142842901ba21b44538c95185603940b98892914f) (ReplayFast.packedGroup 6 0x24e636f858e926f23fc6a0812b1ba524d673c8d0d02563482499c51b2829131626284db1d0d24c60779220925f379c6fb84c31bdd24b63868260925739e468a4929ab0a3c72218cde71bea10c46f5492782e206fa492d33f2829248e2b3963908bd247e48f89219242135c9324921a13a136c862491fa2fe3b8c48ec4d51ddd246e26d84d921fd246626884d3099a441a353c6a70d46163a48bc5ff04c11ae635786b904c1048e00e812286630cc404f943a922b1c043858260922719e4371491186da2972487d09f07ca42da486c33f0b4e23da485c73105b92426027954c920f211c312804f12012416559835516d518ae31586d10b1d240e8c08f569203239c31248ff825e049c79948fd9b3a049c77f48fb9ae6049c76648f99ade35d42178d6c91ef1a3447ac7550e3123ce24289e08afb00c4028857c805b1dcc01648f1918e3a8a477d4a706c20d8c546457d80fa531c3b4857d2755204640884a091db3e344728097085a1022475c123034d23a684882ad1dc1239e34d83ce91cb3e342348f8a91c70a947cc48e18efe069a46fc8c10a0228aa46dd41304fa046442948d78db222d246ac69b11a7013c1e748c589322312467c2a1054a3f4a465c0e90245231e15082a51f8923162428b60918716c401c8bee91832ccc518830d165122fe2cc84f2917b17e4a9447338e821ccc36348bb91762c1c2858a1a917714042818a1490bb217474948a19142121445084991699229645288bb1ce2088c82348bb844a08c471448b78cb6556245ac5ff084514ae295845a916727142468b04912f0c2c0f18896827704ec4ee48b1893627f229ac6d90a6922be19e821e83d71b640f548ad871604e413048ab845e22a61168e8a914f229c15082891dad229e774829520b922967028faf04563d62451cf631c1e08ac7ea48a1967e122c59d415182a20534013489f8936272244cc49b07750d06a5883408f8306f42b546698cd21f0474e4897840a44bc9434895912a12644e295fd2c7d225658489cd090a57f458a4893a47a17e422f425d87d60972062c0c504a1223e031805f034d223606b81a6911749f425748858532528a143c03f050d220e44188851e5e13547854885897a12fc7894883ab663cda43fc63d0f4e11dc97e4879813e069a43ad4ed1726184c5d148718d020082437c5b50d024bda436c5bd0e22197c97b954d06a11e1e3c3886990d204bc0948e9a90d3351c0958d288f0f572c6a84005800a1e1a2e9c0050ba509d6002827482ff00140bf4867800a54aa423c00521b11fce00296448f2f00145fe4767800a590a3a3c0051a111d0e002931a8e7f00148c34739800a4252398c005284d1c8600296288e3b0014adb46cd800a5232339c0050ce506ae00281aa8ceb001499d465d800a56aa319c0052929161600293b68b030014903457f800a19d22b6c005267915ae002934481df00140774569800a1b322b0c0050e85151600291e889db001442344b5800a48a2259c005231110a600291ea879f00143194351800a462a149c0050cb90a4600291b0850f00148c14269800a1c82130c0050e8d069e00281a6841b36fc6d384491a3907ae00286730965069627e8a5683371424a2c41938d361b1a086c477262501960028065079d001e9a5886e800b001c1068005021903762bf8408800f001c0d2842901ba064c1188223045a30bc60985451835064e21480dd27d2064c0d28005046208b40cd940f197612dc65b419b800a10a406e93e903260ea443a913527be32ea002c0050ad6066a0d2c00703260ea45ea93e927da4f9c5ff86bb1815066e1fe850e821b001c0c98883096e3142003c193098a1c740c983a9000e1aeca388290800f07ac0c9803b034a066c08691f10fca1c7425a8ce719f2001c14941eb821a1c7420081eb28ee08ac60541eba82e04349f28c7b04562fea086c71d08520374086835104c24f94a118cf6821b1c7425a81a5032600140f58cf92806327400387e5296a52dc62c400781b6066c38e856d000a532466e8469034a04343ae87b922ea51140038c7109da09a20f5c71d096a15b400294c9034a066c9f28cd519ee11a414387e50eba45d400381eb0ac23242003c5850b02001a143c42901ba1c3c9f2871d096a06940c980f3000a52d46268041280e0a1a2b0c0db0ada0014a648cd5034a066c086875d0f7251141348c6709db0b9492444b58336064c21e8427096a09861a893e519c107ae8ba875d0ada0014a6481a5033610a406e856b0ad209848ef887919aa13b443f8561288a07acaee8c668e3b136c0c94561833615ac2b4887f1e5a21c42348894800f102400383be83d707ac63d44b58326066c21f843d08520374a118c0686a310a406e85690ada342c2768ce6852334149f28cf2841b52dc00241a58326066c002856b0ada0f541eb83e327aa335c35d84db19b9066e0cd8ceb096a066ca188cea833706940cd84df19d2064c9f293e919de136c61241a5800a15b4a648cd28337064c1d4842901ba21d425b947127ca309ca07819b196d064e1068005052233249fd8cc1034a064c2b68cc506a2330c23485610e3a1cc41ea89fb185a1b142da8c45194217ac2e88c6503f6126458a47318ac21c74002829119924fec6608cc506a2330c23481a5032615b436283fd0b6a32844f38c2d188a2c142f581fb0ba2)) (q (ReplayFast.packedGroup 6 0x56540d185e30bba17a4330865b04a607a40e49205021245ac005800f008a4ae435b86bb0d621b1439f829105fe1b6439882dd130651fc9e381430f2e26320a1d509208a08ac73081431a3d1ade2f185dd0bd2198432d8117278e0f449bb869d2c2a098414882750cee149c31bc5ff0dc507a602191d32b2a068c2f185e904a6147c12683df07ca0fa44528be9207e47e435886c510a6268453a962728fe055c3c78881061a23420abc5e30bba198432d829104ea260c4cb851480874dc431b804329924ddc0ab81a30bc6515436286bd0bd21a5432d866100ba023c01f81e9085217fc3a48673026d010e2f481570d2a178ca2a81a30bba198432d825323ba4dc431b86c50d660a4402194db11ae1974130832103d20b1c28a890d1321010e81f851f08be3d5c02193272a5a140c5c74637a6e217a40ab81a30bc6515412985dd0cc2196c4d0863707b11a5600c88dc8c6f40741f1cb4f0cba17fc52643d988be3d5c10cd5f51605055e0d185e328aa147c06a80d70cc2196c10c94c926ee055c362903f07c64dc45f441578bd21774b1d85e307b21aeca5584e907e6407414894db0ae24dc40f48261034e1b642ff8157251605ac705851487b358ec81f86c707c64de45f442198346178ca2a851f114a4dc4102c3d717d1068e2f486610cb6094c0e6820918524ddc35b81a3240a0424a5b8c0f08be3d5caca91d3115a188c3d786950d3a045c52f8b8d16062c845ac95f516ba18da0d1c2530cb6198461493770d6e08240e685e30bba17a410283030d8a1acc14882190c02197413091d326e209940d1806b08be3d5c525889712de0f8c1ec420584a6196c3308c2926ee1adc2f185dd0bd20814aca91d30f5e02043d98959242a2d3c8cb89c9105a28040684959839a19743008a4c8f671ecc4ac897322260fa46dd497387ba25ca4acd0b71f863724894820111751ece3d9893d0462256473783e91a3525661ee83df239524f6ac583e907ba35323d9ca330f660f846a782311a3d1ece7d582311cd91ebe0e685e30bba1ac439f82910c02086235bc1cd0bba17a44ca83cb0d3a22b2102cc290bba17a4330865b297a4dc422f8f57040a1adc5c68b032bea24f43da46b78bd21774a5e81cd0bc60f644ce86b721c60f7488046b787c60f5c88943d99f8643d48868e8319da08b41ec90d112ea28ca102cc291eae117c2f485dd297a01ac1048a9d171a2c0c5908b7525ea1ecc3d787a90fae57d406882050d6e27840f18b9512b225245ac4a9d953a25be555896f0462538c1ee83e31cb925be4b783dd07c63e6a555ca33155608c473083d91cd92aaea6b8f9e953b07342f185dd0bd22676358829129b6085a4cbc997133a2a841ab8ab494ff29fc11982291c5929fe728822b206529f684f8e3f0456409253cc9a514f229f42688ef094fb47c43f6877314fe08ac70b892b14f929fe7ed920d14fb014403d4a7ba04e390c11590b694f335a46c9822b1a2929d64d0824d040207fca1f8d6483d307a453a953d18a929d611582311871010e035804317d20f8c581889796422dd444b8b58949b0e342c786a70afe047249ec93d214d09ae234809704d5292e57c8b0b23662b42407cdd304023f42250c46917c2203c25048a9a1ae22a47e84a339f7e44a41188e7e944737241008fc2940327f46b281fd0462385a215c42b2b8127f668a89fb9a8e08c46c949f1845a39224f0c22f046238f24eec231213d1ed67be8e43046242da31bc1e30c6e1ed24e9c09f004d1ce610b81230e71272650a8503160d0e2e1c5832b06a210a416f49c1938208cc113902c9383423c1159022937707648b3858b001a107a4d2d029217e08ac72249a3846234824d0d223134208ac71749a19bfe0894711499f85720b1417e499d869a0d8c555499b90c2282a4cccb7316ce0d5c5c1499786c20db41aa8b6c932b086410b85932ac126464c88b7d06ae2d924c9c7570e3126461b1834d16e1263e0d5857f05c123c61ad836706d22ad233cc67905b5231e47888c705463ca249ac6a705f924ae49a892a931b582c1f2960b07be439478284c721bd262e04f94ce931313ac13046058c0a163a4b6c38112da0df24c3c09f04391b7e509850315f91b6e36f86db100126162da89689307177445683cf06f926062d785b3259a3f6249cc3470db624e24bfc9191e6d25f62fc942928d61a6c38586c692f7049c793497984da0df20f5c1eb04c125de39e872f0d8d25d64ac873e927b11a4857490f921e364a3a0d61123290a461c58261052224f227bc741033e13da4b9c3df1ba51e863d089731b620f8c6e4497387ce0fa487a49718db60d1a4b7cfa307ae3eb2292c3350a4a592a4b6c2b1068d25ae77490b909b6425a4b4c8470c492566300895892cf1b84a734965908e1b8a4b1c121034d258622f8465082615924afc9510cb9257631086190d4d16462cf85910c49256e4e08309134d048e00a812292b30ccc10c49578ce648824aac34706f9254e40586e2925b1c0c49649518e6a0cbc17e494f80be07e24a6c37d009e0dda4a5cf871ed20a6474d49498eaa19724a3c63f0476022c1c787590d3609824a2c30d15dd12d625a81f892870bcc13046a1a3521a824a0c4d7110524fe44184db248524f636d858e901314fc404493b93a626a418689d0834b14240d246f7836a1bda003c0072971) (q (ReplayFast.packedGroup 6 0x11247dc402396622d140118a2c96e706340ba48ad8eb222b2252c3e509492dc61f08c928a33150428c4781867e1e02586c3f5161926961ad89a49237134c48d490980522422438c5f510e102ee05d80d88c2f2dac30b4b6f87ea4ffa5b5c0290b0d1bc628d84530b16108400e858d0961186e30d86150052161c2c744e189fe138233ac3630de1118e31884628be717cc33a4725867e1c92137d54904dd2d9e23b91f88133413c8889017224e026488d4b63a32a07c4a9942a7854e0aa47794903884a240a4bfcccd22023a2c21f9128899313244bf4b619246159c33e89610b1d2c8e591891929592d7e76684db20a52c8e87f910309b23c3221dc43b1645181601485870c0925fe267897e96bb12dc2688eea8267126c0994b59a1a6432426d8efa96a33ba426d90b88d6f1adc22f4a3d96a228f259ec311062a2972435c50710d5250618b8a2a926b24d40e582f8888313044a090fc88772cf421d8441213d2d5e00a81f6968f226c56b4765aa921d9259ed0b7212e111c85a4b2980261b1a591d0c3213a10f485a4b2181da069a3e9ca4914e61f4c5034b1fa136429472290bf2166150c85648658bba1d643c18864947b294c1858a3c92eb0cfc379494592ea29723a6c94514410e563a6839496371c7c3c5856296330ce41704b15869e2dc2302c6cb0c092b260da8a5293271dec4c9493fa48624fc92f88828a97152c2a6854f159129b627d850714c2474455c41e983d214042858a6c89db13b40094b0da57e49f49ff4b099b8e049c7924b078ef610a215fc045057d2c1631f81f495fb0b7c1b88282883b028420e45e58bca163a4b2c14b12c91f061c087c106f115ae1c0837929660bb42b548e1837a0354042808711c125960cc845b02922592577d3a325712b7656e820103fe3d0256ecd4903f6356a568cd311d6207f474e429185220fa41ef90ce8e8f0654465874705c12b162af837688a311441c0427b84f62b140ff81fb17752b3eaca82fe95970f7c7cd4ac584f62f040fe8c3c957f3fa46c241518efe054255dd59510a52ad601f95d8956708040fd8d6095571d6432d86b311592a9638e8136953b0284013427784e609dc1904a9b9a2e088c6b54a939c1e089c7b14a91845a08847194a8d9c9a40c47c44a79832a02942d14a4d91e22a4c1b18a9a94970d545494a47869a0d845524a01895e04da4d2c34d06c22a424cece3d1eea088c8114995a06e395c1118f9493230e342d18027034e03b4180498da00a263471882211c192636113822d1ec1260e1709347050525d6580830f16ad25ce9569160904f2c6c2818a20829b02840a68026866b0cd41be814b104d23ae2a288ea92df153c2a68a8c889b152c22649598a9e152c543495392a60df24aac6a902424654aa4858f250609dc1bc47c5a0521f147c0414d8efe05341be493da04a38fc1118f76921b3a14111904c8053197c01448dd8aca33d2468cda31b2e136c69843e387c63552455c02f2341225e29d8ace87c70f8c6bb45c58392171441a81d8905b0df41c0826d068d20464088d4504523522408c225045e35aa3f8c2b912a9145628a8cfd044e08b47b247d19d063f0c11690d08f6738344558e5482a305441be47af9c1208bc72844a1888a12823c7ce23045238f235bc4230a461192319c93d1f563efc1f08d4e89bf0f9412943e384423682021c3e500850a466cc83dd1b39094e2d981fd29bd082e89d905083c7230c79341a389a63ea20abd44508d2204204cc5f10131050e1c0837d0562259a04ec2291ee9026604c84690fe25112021c05103fa576a014c2530cb619842f485dd0bc6010caca91d302861a5404e810922d6002c006800f008a4ae40ab80290d761ac4362873f05220bfc46b873128fe260c16e402982ae068c04e920522d600340058029008a042412992b90bd2050c34a8043255a474caca85e30bba196c06581e313ca10a448694c10db217fc2b2928a83c7214c5a78a7d14f229ea0abc1a3013a48148b5800b0212094c95c81d10bd2050c34a80432b2a178c2ee86610cb64ddc22f8f5707b24f1c5ba8b2114be2c0c0ab86b10d8a0a4417f8b6f16b2082c0f18fda82af2c0c0408b8f250e140c3ed89a50f520c7c10181e316b102762f481430d2a068c2f185dd0cc2196c129815707c6055c3d785e902861a5402191d30346178c2ee865b0139055e2f481430d2a010c95691d32b2a068c12984df0d621b140ab89a10c662d3c95c885289bf17a42f187af0f1e1adcafd81a3114a010c126851f02861a5495691d32b2a1774330865b04a6032c81f808109be1acc214829104ea055c36c863329824ae41bc882d0f220a1423481bb0fa204a475a8f1d148e3a8226fc7af0f1e010caca8081034640fc452824d0a3e17a40a186950bc61774330865b04a626840978b4f105a2724531869f0cba0474234820109be1b648ef8fb48f5f17a40a186950086474c0d1947f02ae1a7c3598b4f13411e3e2f481430d2a010c95691d32b2a068c2ee93c7079618cc34e81568d6f17a40a186950086474c0d185e30bba196c8ee86b70d621b1439f8157134206f406c80bb11ae0f6235bc043034647742f481430d2a474caca85e30bba198432d825301021adc1f1809d8d6610a40ab88d7037a027406c43e387c6268235bd03f08be3d5c0f4cb8f0a06297a0a1c04323a6) (ReplayFast.packedGroup 6 0x4cfc18f82c7010e021406b80d50c5a05341b788e10f86156c9088123083918b611d808b2302053c61781a70246107a0a6c02904ae0c7c043808501ae03540a68371009e48440a8d24904a1053611d808b267e0c7c158814d06fa069c475812301de05442999415083b30bc211415188a6179c2f086b30db62d820a7c14f083902663348349120e021c06a802907ea0c0c04c83210226095c0a8862d0d2d1c3628693268d2f0ff43be8429048e40fa316c4fb264e0fec22f8f5710ed05463e08379184229e2089c06b0396073c00c88d91102340c0899619259d026606a83f5010e021406b80290132095c11d808b0efe054428696170c5a310c0524151813219a4163802904ae08ec04588e102220c7c06a83f50692241c181812302a21626123858882a311d403587d10e8e147c5bf939110ee4b3a04cc669010e00a41fa8099039a095c12381510a1a1a74b0b8b87042208541be87551881054604c80290cd2095c123831f058e0354043808501ae05440d381230b132c64214415184ae091c0e6898b02a21b4c21445318a12210204cc0d50cd20d24043830300d61a5c0888195014a02642cc801911b2220428492ce81331a5c0ca831f0cd20b1c06a83f5120e021406b88eb01de1f4438685310e8e021c1ea844107f21fbc04c858924591c3601485670e1a013c381825717e2094234bc3f50d2e14340404697863e49241fa80d5010a021c483866901ae069c3e882c70d2e1d1c1ea8813029e009c077856301320fe4220469781ae212c06a89070cd21f4416380d70d2e0fe42b1871d08811a5e33480d726e21a5a04cc44d10ee026234bc31f058e1a5a334c087010a035c06a833f187e19a4190869f13a6311c0d385a3014619a41908087067e035c06a8085187e1a7c4e98c47034e04646128c44988f06541808243234a4af2622c085187e035406b8087067e19a419089d3050e0d741fa8475120e00a4181806b034e04843e880230e8f4dc47ab45a584661692334c087010a035c61f833f01aa19a4013809f034e0fd418f87470a1a585c6138c43848e08543618c418ce620023e8d37108bd1ebe3e887af046208cc7c74c3f920e14566fd851498771d543be8718985f164c9168382920f00a412b823b011630bc4834c3386660de2483c907186600a412b823b0116238404280870052095c11d808b0efe035c06a8c3b0642046417882510e6e15ac0858bd6987b383c706856f1c1130ee06a802906ea0c7c9fe922d070658c2619c029186617e412b8247067e30aa619c087010a0cfc06b80d5120e1e0413480270e4a1dfc61980a498733ef42618fc49867115c2fb80292bd9241e014890704ae08ec0458c33185f17e46174c378e6e0bc41284c33810a00a412b823b011617cc2da9631100217843598c2b11a640044a69551064130be1238c2b8b6a17844804b4b805218a2598cde5085a3be2483d37100522f141fe83f5067e021c06b80d50052179c2f085f30d861accb18858f120e24043be8b31050e1c6c2ac95b9026d2cc6b0b9327276a19ec1708320952f03fc07e8a0686cb17a412f416582ca2cc454b83651695309e0148256984b042c3c04b83aa9e0cb6176832d034d26ce1ae80239686008a34bc01d0246212c4d9466984d203a4170436b8d1a25a21aec6970cd105960b28b8306d62aba0b2c35d02c93036a618c0c984308442d14c1f8ab2505260ec99724e9274e17680e913a6069a60dce811f82088c8244b73832a2dca590c17102d6069a554c14f0a6d26c64d8849f26f5264634f8990927f2bb4307874c920b2bb42458aea81d303a4590488395522412220c93f110613642204c17941e0c145094c1599023d9a572c32d02d60dea494c31515c910c621889290872112c7834c138b7a211c37c862497ff2ffc6094a83a95e166c5414c13945a0c5c5984c11922e1082607c31506220c1c51c45fb8bf617fc2144c0d9f3e33647044c0b94aa30262458a5a980f16d4865936d2bf9300e009856497ff0c541888a5297632ec4a5a49178bf6245a587d0f109322c3a5fec8b5294a197253bcec92aba121453b4bfb8e7657f25a4c51b09592bc65d28af096872d0c2458b4897ef53f424f848b13b12d3656d848b15c12d1e23f8b4c92832d1c44d8941165d2fce4a4832097e3197425a427984f2009a5f7c3cf122a0cfa5f5c36d06c22cda4d9c4ad026d26c64d9848b1361212623a8473267e063c0ce884897cb26bc24f8a7097bb0e3434f884693e7127c4f98503135d275e5a4849f13ad2ee65dc8c2897b32f040104bd58d36113a5e8cbc12bd92f3e3aa871a94870c5c1858a4297974cfc4814bc9809e1d9a5e3d221026d2f162f995ec8e9b1d344a24bc3843a262c2b494c484df1a7c1374bc18b26162c2f54a6389fa298a5dfd10909a63c425ded39116fe0c5c72f4bbb834a066c18b830b09fa28fa5dcd33f230125e6171897905bd2c66300932b163208725dbc5091fbd2ece49184649763466ca10493388be24cc2324bad897a44da575ca1915d60c3457d4965837a05ec0ba81990ece25925b2c36516c92ba651e8ae8832306440ba4ba98b1a18924decacd091a26f25d3d4f92c66127ca7c4b8f8e7611e25c6cb0f093e271a5bccac709162b025a2c04f1229254e1998952889311245a28fa5086e380a5a2c42f0866383a224ce071f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6434e861707f2141c4034345821211b4399897720b6097c12a87590bc6251c32e857f10ce09fc10980ed068907a620d81650d0207a2348cb2714560c3c56b41e9821225dc236894103d2097c3ac85dd0d8e197434c893b15a6185c03a8dd31b3a08bc6a841e9928225dc236825f0eb21b1c32e869d03d11a06084856b083616962d286698eb2097a2d2c97708da1b1c32e85898d3a2eea2b5ca991f260a7c7e9450591d23dd220dc50500522f042368bcf1006042419684b30836527c1f487ae8a0b25040148bc108da2f3c40181090a0e0cb2264cf8121160aa4860444d81d20a021fccf81211608bc85f41e99182141446f416582120fe40148bc12bda1c7c28a81b7089a07a42dc91ab02f612cc0b288ef149a02bc1d044b39c7a3dd4118908e83d30424226841b07f200a45e095ed0a2a06dc16b81e91d1228b459c807715b107a6196905b1d1207a493e827f2352573a226c10907f200a45e095ed0e3e14540db832d128211342dc91ab02f612cc264850b036113266b28937141912ce4788add2c922c4458e444d82120fe40148bc12bda14540db8abb15d210d460292110a6646a4b0e441b9a8e360c1168d1487f3095412f863f071e0cfc236865f0b021e0c28a87af048a180c1aec7a70ca50ad639d8472804752dc01142b18a9e153444b40238046095e1c78255984e09520a8c7f9182a0a541569020828713245914099a42211da011d3710d7a008a02ec46508be148445a4023813215c40a1931106420244014825701aa536c181806b02a2008c158805d07f2252436886d30daa1b5c2588281043a47f412883d105e21b14b0a42b1a67e0ad41ae82b12ae63d5c57882470a3d0ac634f8949125a1b4436a82b086bb1d544128bfd08bd0ad63aa87190f161cdc36886d717fa1e5c140845f1eae2ed44d9402382a202642b8814326220c84048802904ae035c06a94db00460fe415a866900520d745fc81890f5e2bc423b9211180a1fac0aa896286bb119422f92110c060d749508565029253021aed3d50d6e258a15ac32104a20bc43e0851480474c44014830300d64cfc15a8bcb06ba2bc43d787c102420bb4011435d88ca117c4999415176a156c287841a856b14543e08c370ad505460a1832101320244014825701aa536c0a8835d05690fe62ea8f3c86bb50ec12386d712910ad686584290d0209420a8c0990ae2050c98883210122035c06a80290c5205441c087c11016048438e850f026d054604c80910052157431493fd0ae2050c988825702a252f432492a10d5a0ac6258844082a3026404880290aba18a42b881432622095ca6d933f02a2237415885a528750ac69e9828106ba228460e415186421a7c2b893110122202c1fc4143856a050c04c8091009e00a412b80d529b619a418f815082870ac415a831f01320244014825701aa536c259814322b2113423b86490b1219a69958428889b53240a1c2b5056212cc04c80910052095ca6d933f0cd2050c46e8565031211345788c1a89670b1c18f8099012200a412b80d701aa4d1c348915929c2536ca5e911f09651a4604c80910052095ca6d933f096619a69958247085112ce04880d50052536c61780b9083e3d5c578851e85630ad418f8099012200a412b80d529b60ac4027875506e21c04a1d84b304a10ac604c8091005218a4158845d0bee58c22c4c25102861a42158c2b501320c7c15882c70b120df42b2963712cd1626048802927fa48b412b80d701aa536c9a3943b2196094215ac66901320244014825701ae15c4a6d901d056a0b8401f8569156a009c0b4805d08ca062499f8af10f5d0ad63348099012200a412b94db056a162428a46698132024401482570cd20c7c04880d701aa15c4a6d901d009e1a5c170856928562ad4128814928751a5e3aa92730e6212cc13082510d3a0cdc475466981320244014825701ae15c4a6d901d0c5219a4170803f0ad22ad4013814b02d2017499f8cf48cd3026404880290aba0c7c9fe80d70ae2536c15a89830506169460394bc8b4b18a412b933f11ba58dc9e9455d8b362ea2011cbe70045106e5d9813681f329dc07c935287f3024401494db05ae432c60386c317b2259446e432d915216943d9420f81722eca04cc6bd01310626428814f979a083c88284451ccd05367528a64813317a404c4113908e008204cc25f07ea0c0c01480d501ae021404389070cd20d2404c814d0642044c3a1870d065a095c99f814f034e0bc417682510706062439b92c106f20ddc2ae938a8313259c0c4841b0e6e57f2196c02901aa035c04280870cd202640a6832106060d2408987430d3e241c19683f908ca1a5c49687030abe40045c183768d2f241c19683f908ca053401480d501ae0214043866901320c84181834902261d0c34b82570f8230dca59469785da2b940d3432d8052035406b8085010e19a404c814d06420c0c1a481130e86241c196869707f62b142324743814606dc4c8469781aa035c0438743010a0dec47087c30232114c5a48136865b0cb436d8189868e062454e414d8cd20b1c04c8907010e021406b80d500520fd418f825704764cfc045814d0a1a1a74b0b8081170e06540518c2f0c5a10743e1851b0836114c81f8be909a244fc2678ed1044a3ab2316c69d009e1d543be8260883b0df436d896c829b00a412b823b0116) (ReplayFast.packedGroup 6 0x4c40186711f0a52cc04e41e98d6a1aac3d940d381a6097a0dcc4b909a63dfc9138e9a81a7074c08480191f0e01c42f085e70e6625dc0698255017e49ec7c181b9079e1a740d2835b1eea4a142698e9a837306e474d92851eea0d6c1b48a5c83730aac0f48f7481a7097c0e9810904aa02fc069886882cb034c09fc0bf04a9034ea9c809280e3034c34881b908da1404038948f141a04fc570802909d904fe29c874f093256a430786110c0e2b8c56c87550e32157c2ac834915022b7c07d813e80e3140434880d30a72141c0388747142501c634881b900e21404283816500e60c4c084856b12ee11b449489c31292123a280c1b9021225dc236869100e2140428386970cda00a4334466d946a19b424c82011f7d1a5e03b830f0cda00a43ac865d1b8a126c4e8466d9aa22acc2e885eb0b6a268c407450183720424399897708da1a4403880d30a72074c280856b119e4a1475345018d2e1d642808755167a0da418a831114b619b494989aa8d2f098432e86ac8cdb2f0418a81d3060e0c440848a5b1472295c4a4927d264e048459e88032c560da430787c11f2d06e634880d30a7216dc3a181b9291e283434b8265137e00a4aac8ae106a21264ad486fb0c1e2b8a0dcc7430d561a4403880d30a0e09943c187a7134e126c0dc866d0b011d1e1ad923e8e871a4403885070e8519b633686fb277d13c627892ae8d232504038423d8d221d1c1838315147501c611e919f03b201c43c880d30a721f443c5943315a91e2e8cf88b703b23e04132878b0992144c3ac875506f20cac34089a08f233e048cf8d8f1fde074c2e8953f005217aa038c23d233e0764069853900e250cc57b478ba33e07647c08265116e1f0c23685d9a182144c32e82ad0afe09fc0728eec80e33e048cf8d8f1fde074c2e88a2b0bd601c4279c02913a908f6283823d01a614e427985d91456201c34e81b50d8e1d643aa8b2f293e2cfc5a0860f072b3f9c39383948bb313cc084873308da034c0e98d470bb21e2c3c885808f171ccc4bb878a8f231a74531478b94ce074c29c825f04aa2944065835b0376562401288571eea1f6c53084950d021ea423b8a5f1f0a080c2298051016a3dda2ecc4f30212074c6a3873308da034c43480710bb200a42c0869d0a0627a22ecc1d30a06042412a85d90d3a1b1c3aa949f283a3dd22eccb9f0f220d6c0128f75172e05cc99f91bd18b913ce986881f0052161c35586b50b6e09ec45b82750f1513c68c7915909e213cc2ec94f684c736440fe8ff081a71fe413180d3261a1f0c40f823d0052212c0e98a2b13aa01c46c8856f1b15212e93d8f82903f4c343e186ab0d6a16dc16b85eb0b9e207c13d86930b0a1424533860f14d21b54a90886a903f4c3411e87c28ff3034c13187d08fd71a740cd47d1a61a141c3e1c6ab0d6a16dc1328f81116e0d448c990bf0cbe304a3d9c3cf0f1706ac9df426381a6098c3c58743a61a1ecc3a185870f851ab634e86ac8f871f0c336877b277d1f0e355827b0b011ece98680290e861e2e28389408e871e2c3a18ab28f1735440ff8f490e8716dc448469384f616dc35a86ab2ab217ac13085d118263592131c9410f161694131874289db1a5c4df426381a61aac3c585870b4a09943d389a7093613b40dcc1b90d5616dc132955905ae17ac50f83510d2617442e7914f0dae1b5446d881f14222874a9085470f9e0d4c9d48263147d1e9e355858704ca4c343d384ed8bba13b42db82650d2619b42c047a78b6e0994aac82d70bd60d4434985d10dfa1b5c46d8b890a8e01cc4ad478b8b4a034c3c1c2650d561ad401485b72ab2098460982d7261a1a4c37e832c8e971d2c6a34669935254fc3344743937e283434bc49b00e63712334c49b1b8905966ea82a3054a35449048d3c81a705944bb87330e86034c3348109232d19a6399897702ca1d0c069810908da4e2c34b86690f161e9c4ea8a2b168201c43c147a7aa7e36546c88d930dce142c51b478b88da4e2c33481d31f0e351c7c18f850dce55143a5c3e91ef919a63a5866913911d2e2858501143619a634e86690d8d1a5e236938b02ca1d2c34b850914551a5ea4780290e6611b428581b10d2d1e0e6ca8d910dce364a3a5c0d30b4a11b49c5810903a63e1c7c18f850dce526230bc5cf0bd51696283823d8a122852069c73312ee05943a185a50c2e11b4084938b047a034c407874b040254fc7e98fcf0dce2d023a5cdd11baa1b9c51b8317166d034e4df8ae315ae28343a5807301a635441188dd2847b11b49c585a50c2e04240b29569047a074c18a8d511fa63f3c37389b500ea29a211ec46d0e6608f23a3ca1506122b9a11ec3491136097c2c0869f1252256c11e8a128e87197c34045a58c2e1692356c315060e28ec2808a3e891f25dc39980290d0204241a486ad1282123c40781b1062e2cdc3078b34891f2b842478ad48d5b0424356956883bf077c6a846ad80520e041bc86ad062a0c4459e860f14b51ab6014834928fe40fc20d832b036e151c494461782ca25dc39980290d02185a34bc379070205240de8029021235942e8888f03f24ae405f87c105ea06dca594681978216d431285eb0b9a245230bc46d27160d140b2441b9442287c50c8a130c1e0fe60dd86312b310d1612a80bf03d356543e041658836059408481e9068a097c3ac85dd0d8e)) (q (ReplayFast.packedGroup 6 0x14c4af9826308b24e42298c97708da0b7c25984af0a62002c1d78bf10eaa18a2298c7bb00d912ce38684ec837327043c78e4883034e040c081b907a70f4c25989f11f09113e47b8735089d0ede3078a6683734e040c081b9004a0b5423682bb000226840db8d650742151c1188f87076e133c55f45038e96299c3078a688373009416a8001089e1a6434e89a1036e35941d0823103723e1a0c0c531067e16d412b80250a06157440193fd28524bdcaa68bc10bee0d440c04503867e16d422787550d1a2f5439a86990d3a1a7c38d82db0bf217dc30c922701ca0a0c96485028a6316d412b802525de0b544bb86810bc21a5c2c8855d100650a42fb81818a620602356c3ff0cae456234bc25706e20b544bb86810bc216d4227869910b211b44a4837504aa097c05f8251235e002c1374691a9de2e0233fc02506e2113c5ea825f24221a645e08239284a0ffa334c7f104aa065c1284657a32a0e5a2ecc09d2b4d16960239514876f011c2dc8001134215ac131809d0aca0edc9da810701c614da2b5c2432429098eaf9856f04c63e0a298c5b5000200941f68047056a027413793b5020e57cc070c0e10a61158e14193d30a0754642b143d38966278467243c5926e4d5a137d449020e005c13781f8872f097c12a8239017e0ffc128806707a50c169028787044624aa0c0c7230177133c49e40b396ce48ea000d4f10b4a009400087eb089d0006059862916220f542b58025050a02ec0658181142e288424a930b1b9220fc00087e10ede0e5c3e4831c830304bc6e483c5092a204a05dcb1101763724281812f223a285c2a88a20817712545c640b384be14244408a210176183c1ff830507722864427848b0c6202cc0c086892a7215544ff43c5804a372472f83c5099115ae2b585a48a0727344d389c70c2206d42818651139620f434e91b7089e1f8c4e7456b8af617842f3856b0a12287c50b8611092a194485b8ca5107e18a4aa18bef0fc21a7494386de8ad7179c2ec856b01761424440456b804a176421283d5050a142450f83051432122c84b84d1212e410c2b545d98a12269a1e2c3c5033515ae7be944b1dd1132632295fc81770fb41d7819b0d3a02045c3818d01750c5611d8254860b195c0cd409d84be023612a80bf2a7101c62ae93ba804b027403885e70bd217840128265011a0c144668a0d15c206d418a86ab09920f3c3178763169a45a2264c5e70bd20c545708a0d119a09942f08ae30c1e124c56d8ad50baa20241a886d915bd0c565708a0d08da25dc5698ad512921974571860f06c6202424995a3247e2b7c56d84950a72203456c4305811a009413280710bc217a42f3809d0a261a7caa483050d6a0c54132896909920c4c57f8b0106d2183c24990d715f6097ca3f8380860b02740468513004a01c42f4810908da25dc4a483048a2724a460b4305860a13265098a210a9a1d1a182c56b06920c4c57f8b010c1e1bda046c02500e217842f485e7021202741ea8f81011a2b8412a8ad507762d3424a933f20860fb484d408d9f02023435a87550992144c1bc832b0fcd02367c08265011a1aac8cb8969108e1c4419f801281a7091cab7408d84ca11b44bb85d8804b01c404e802501a619fc0468a13060a283c1c68668811b24a4189838d011a1b7a33fc5e908da25dc2848a13060a0d6c507894908362f4c0cd4669811a066a069c5091419009606980710bd20274334819b29e214244408a13004a28643b186348cd3034c33f80710bd202742848a1f142619a45104675a04e42dc1128f7c894742e414b8f7c81a71ccc4bb80710bc217a42f3809d0a1222045068a1f14261d4c1ad81bb01a628843f583ce81a74a1c3ee88330fb220c4307930b1fce15bc98f409d813a01c425180d30cdb303c3368a290616289a336c317061e2c92069c69f013a042403884a303be072c2f085e90bce099412f81b7248e034c1e786b506a225a436d880f06f2204410086419ec208a47c940d392ee11b44a481df04aa06dc12480d31319128e2f085e90bce04247f78f810946485412187e68947072c0848f810d3e128c92386b504ca0f3c4b49196894711b44bb894904aa097c0db82492052034c110908a83bf2acc0ef448f817e0e0a18ac6850a020f3a188c18d033a21ea183cd9504f73fd47c342398e7616820d8c1fb1a55027603885e90139034ea5982f50f81027604e8071021209ec06981b1047228a41858a27011a128a11cc317061e2c94281808d166506c6069810904f601c404e8311060e0c5451c808d0349034e04e846d12ee08e42848a3514520c2c0dd8a27129228dc0d88363072e034cacc423992ee11b4084809d00e2074c1888307062a28e452d8949167a0da412f848f18fe04845e980bf14aa1f0411c448f813a0c440d2409d80e217a4247930d04f619fc04e80710a12222451a8a290cd228dc342868b09fa28c434e85e110020f3c0128641145d19a694387d910620d8c33a856f26a102362f3808d24fa31fc8ca8741231e2d8ca0986430db60d42280c6ef04a9123e04e848f0eaa1b1c34e85090945123e03885e9013a142451a8a29146e06c40dd848f250d034e06987dc89db4564a7b8080891f0d8c3ee8fe701a720cc393930b0ade4b7a04ec0710bd2074c069930d003209ec03885e10bce4c3412a81e90e6e091c32186ef1ea6) (q (ReplayFast.packedGroup 6 0x4e0401282dd22d6003418883b79782087413683b68623000405d8181000a03849c0802505ba45ac00685bb240a113c19f8bf902f61424188880104e60872188c2090b36180c1098239086a2ef43e941b1800202ec0c0800501c245ac00585bb240a009419f82570ba2498c23792b90bd6092c0d886870b8a32e41a885ff072d06c600080bb0302001407085bb0ba24e04931869f240a0094227833f08da0b74ab282710b1e097c0d8809d12c106c69028bf902f6265c86640e18a2a06dc6b28add091e08cc68781ff1bf1001600280e1240a009416982b90b7606c40c080bb036e151c18883b78a0e2d3a188c46d039a178404e845f08ca48f4301869917aa2d82070c1b1039a00140c080bb0002095c01281b71aca123c070831105aa1a3434387870cd220d440085cf2932534c1db4311800202ec00281b1036e06046b2848f09da03860e68257004a0384106c6b50d0e08341a885850bfa20d2106c5b9039a18049958801232103862dc802508da25dc07082bb06561e1c1068bc123220872106c32b242206dc1f6809d2be2212412f837d2b2a2524637884081c325dc2dc8025036e0b7c0239171008e00942f083ed013a0834070845308e506c601281b105a611b44bb83b1046b498c34f8949133e02740ca882c8363001411a81810176000412b802514ea00642e88311057a1aac35a868d106a06c41308917013a1b74a9d431197d209341008436846b060405d8001004a48142dc824d14ea04bc2e885eb07aa0fb41d7809d114a12cc28f8bb704de014c245849f228601ec3b4875d09fa0ef2002c025000a0ae40008181062206dc2a3916b001a16ec90281c9017608d410e8bd506de28f42b38188846b009400282b90002060418881b70a8e0824168920503a20d2405d86030ade28f411a8611086204ac52d456f804a00140c082d305a248142b1d13f177d0c461888025000a0b4c281c9770763095412f80bf04a10c46012800524c61a7c188899e800b06040008025000a25dc2e585b7057a1a1c0d881cd0bfa163a0d8c5cb0e7a29d4125811d242900160c080bb0002095c01281b107622f0428181cd0ac61a343498835000a21d424785cf29a5158e0128001017606040d883b10a06000427680ba8a072fa412683e7025e08046068a5e8763009400080bb030206c412b85e10762073427683510c0220d2276c1b71aca123c2768d4b099e355a276c1ff1fd2133c7a7448f83f6080468843b1849a29d40978201091e0af41d8448f97d210de26783b39c26205c7b343b187fe147c606915914e231dc8ca959513e506c62dc81b1178217ac8d583b10766174416f800d278229d20d8c3ed086e2ee423981b72be24e4462d812f025606c44344437849a147c09793912bfa10be99f8258841b57c42b7820d1aa607ec6b1420d840207fc7a54181841a00942da8181067e19fc05d825706d617844bb89010bf210bc9c082dd086e04dc86695d7013a4f4c4cb443792ee11b45f789490b1110be19f800104ae25dc48085f70bf2166c23680bb004a0b8c16d842f086e140c30c809d091e0e5c276826d132e133c7cc4503867e24042fc80e50b3618a44a48563179d1126018807a886f3854546442f840211ac1e3c22d15350836012818104ae080e902836b05c6011c2ec41818b6a02ec0008257004a098c1b589770d020604106820303920ae4615859b0bee14c4247420384ae0dac4bb868108da16d413182df0406073c615861907fe28041e3809d0d2e123a106c025000202ec0c0825706d625dc340846d0b6a098c9c082bb040608340b987150dbe1592106c45d0bee006461542038c521c5431491bf129228f4224820111f208341118d19085e348a0c0c00104ae00941b589770d0211b42da826301764814ae183ed08e6142421b820308b206048ab8ea30ade3aa20c0c201030215bcb0f42038c5241841014437804a000405d825706d625dc34085e107da570c2399205008e0274070c26f276a041c07095f0840718a49c88949147a060461e8fc1086e3eca0c0c2011a3e088c6b840bb8176060412b802504061c34281920522d60b04006800f03721bdc3348687043a58742588b5c8a07140c386c20304ae00941b5c5b70d561ad41b546f79c7e420c119909e8407080c12f80250176113c0c082e3240a142437b809d17661ca237bcbf902f64d2448c8eee840702ec0c0802505c616ec19f82030cff2f045ea8802840702ec0c0802505c60b7428480010b760cfc12b846d12ee178448085f90406123e12a848f04bd080e19f82570bc216ec48085f70bf2166c8b5800b240a07440f092632572080c4a4826d0f560e5c3ee9219013a4a1c52a89971812421a32bc4cf09a23bca05dc65703924814012818101760b4c8b586f7001616ec33f8349013a1ca4491891e8def29f42678cf08dbf259c1be469792f246ba32bc0bb0a0700044d081b71aca00041d08231003206042848257004a195c34686870a062004334c5fd0c020d4232bce9b05be53147c384c71efe222c63740bb8302095c01280bb240a195c2da826305720b4c23689770d020724615859b0bee14c404e86688caf0b4c1a48715123d14c62f09205039216d432b9262817716d405d8263839a25f205dc25710da1c8c05d80010032095c43689770d0230ac2fb80250bc2060428483ed08e6) (ReplayFast.packedGroup 6 0x9141ae448f8cb600a42c386b1115a1aec32f85e90eb2119422f81732422245c28782df03621d242548730887310e428f4481878a45ac9c0800f12150f1633c83c4889f00348b54069818e01a2223c9211dc62474779443997d20f941264437913e22ca20dc6d706ed0346068942087bb151c1cb43d99b2a0ab469743d18ce612aa1e2c2db27320b8a1cbc66d0a262b4a1a7c861133629741a78a4e863b10e48554319928a290c3a643058c021b8a17fc5db05fd0b067638de504563c02137c4a320b9098e0e68669106a07a211ac1ef04a9085610a8250841b09842c2864a84073fb40fe8f7e83bf197c12f41818b9e045a067d33f04a9027623c80c7257101ee1188e42804b195c77184d32141000611a820d0b7e181c90281810002099401295c306d611b44bb820304c61a0404e87c507da11cc03d81df129256044828aeb019e2bb20efc2c1004a00041328181046a08341b5897704061a0403d95c307da11cc2f092050b7e098c3e2809d069218a41d7826f03be106a160c235041a06040008265004a0dac4bb82030b7e0c620efc30511f501ee132836b12ee080c34083ed0bc20f5490285bf04c61f1404e95c303be006461585ed058238346a88f611f6e3eb47df80cd00560254216805308d210243ff877300f61e1c023826e8583080475e420d846a4814000820d02a640fa106c2350b7248140c0800104ca00940ef903f065a08344bb82c10bd6173c12f80cb112a28ca160c025000208d4902903f039a465c0ef818107da28cc16095950992214c48242c184b24cfc5d3420d839a08320efc1df1fdd08d611a81810002099401285b506d611b44bb82c10396054c33f8c2b0b3617dc18e921d24c64e04298800b04da252415c92b90492097ca9c8997262d0c7611a8025030216d416081cb0cfe0004132836b12ee30ac2fb859b0ba2054c23687c5131a0e5c18e82bb0d590e5e2fb86190e2a25242408ae8863b16d40e5867f013a0dac4bb8c2b0bee166c2e88153039625dc34b806709660e5a160c0250002060411a826506d625dc2da82c10633098c1d842c186d625dc2da833f076219fc2fc8c2a846b009416081530302000481f83c505a611b44bb823485830604000802505820f641e881c9270216ec16982b90a8e0c641ea8bc10bd62f542e7950707ba24fa18cd2c507ba111c18c90031e1a5894834431986920a142d5843710721fb43e6831915d253ec91f4319863a0c640938ebb05ce3b6a1eec3dd03fe111e6d68d3d09b637521eed0031d76136c80d43d1804a00040c082c103be0f443d091cb29d208c473283e514650f4614283d087b30cb422783d927020f7486b893714420d8c50943dd87ba4d6221bc3490c22111cafb42c1a17e426c722919704664e0484582c11dd910d63188afa85ff49f41e590e10bae0bfa1eec92b046623f21ecc3d907ba08cc6e981ff20310f766ce81ff1ff10f6669081ff1c3d0f4612f80cb07a20f646e99019220216ccaf243d9846216b469095e51c3d0f466a88fa31fa238347a485ab0896537a1dec64903610ede5818311892e27120c0c7590052161c0008265004a17a42f188650cb6197c1888181240a40fc19686690c0257ec32e838b05be5194398431182a640fc1e2926305a611b432e41818cbe0094014858710ca178c2ee85e90eb200041328285030245ac9c0800b06220edc08b83d10d3a1b1c33482d307890ede32f85e907b20ef41db81ff07ba28521ecc0290b0e21942cd865f0bc617742f4923d07b106064bf859b0052060481f8a3303be224c58184318936271a1eece7911fe049c1158ecc878b0f141ee9051044e435a1eec233045640d21e2ce311d1608a472a43bdabc2374a1dbcfe1203208ac70f43118cbe391485f909b1dda08cc84582c185a6136c860420b819a27120dfc1bf041608bc1129034837f19047e84181a13646640c041b1819209420c0cd8f1f023fbc84d904307ca42ca0a9c24304a9000600080250052161c43282c10d5617a40a991e505a648140d8875904ae197c48b845f03023d5c2838a5e82a700040148587004a0b040d888650bd2095c32f86690a2a093428f812f07d2285453a886b02a606fa160c0010eb21b1c34e897708da19745dd81b0837f45642b588a50a3e0f745a741b18002009412b81b1037e0b4c3ac80290b0e1aac43288470cd206e20dfd2050eb21b1c8b593810d321a740078bc6836300040148587004a06c412b87590d5621944238669134106c600081b10cbe0f4a0d8c0010bd21d64363869d11761a644bb846d0cba00942f185dd0e6606c4a4c81bf004a000445d81b105be0b041b78283001e45c450042c18cbe0df4a6289a0837f17a445d85e30bba1d640df865f1342359491e861310ee09ceafd845e837f12d4005826f02ce05b444741b18052186c1ba8371037e06c416f8afd002e03a48d78a75048a1ce20d8c029134248f439c856b2be657ec23b845f0ca50606097812b078a24ac1198d3081c3002caf440bb88de090ca3e400590a60a0a000c0010176060400280e122d600342dd8025067e095c0d882730d561a1c160854704aa1bbc1d886690b8a08742e7961d2a422eea139c005036225dc1d88001017606040709381004a0b748b5800d0b76481412a825f06220edc2f0845f247a09cc9084311800202ec0c0800501c2)))) (q (q (ReplayFast.packedGroup 6 0x45ac011810501aa0ff4042802701461784400883505b625dc1388cac9083095411d808b007e035c06a8269020a4dc49ce8168850f00a45e08417010a009a0b4c02908ba11942da89090bee200c4218914820b00fc9b880d701aa00a40b4825704d20a1c082817308ba11942a285f710060954047870b0e0208ec1fe85850046022c4034169819e4dc406b80d5067e21f412b8269050e15a40a5816919e9203e6ef8df5044a376a11ec9a1047a081628f8205114906ee0dd8ac8900f1d54421861916512016b0b88ea861b00a453b95b1061a23145ad438987120cfa386ce4b0462431a348c0910001184e2da88e685330a64a5d418b8cbe077c959921d001a50ec15985c128524d540cb818b185911ae2af817a878f11ac1e3870c869b1a44309880e82f3157c38f4103910620141a64101837a05e40808103100d20fe31385f7047120de014849514cd20c624c8ac681f300a407c481f80a2572200dc1bd0035205e9fe85bf0b2250a449c4811a25a3a041188fc0901f18445c5434d901e2a9c1a68ab0901f0d541b08b68848b15fc1228260901b1354792480984624042403c17312ea05ba39bc72f0e6e1c623ffc77d27151fe650082de8f234efc37d83508b1315ac10085888a5b1e44587445b814214b422d409f813e116c30088ae8fe741043f8ceb903f6053204cc0990add1fae81c91948fcf26048f047e3a112424426190828fc340ac7c1822521851f66ad8836126a5170e2e195fa8fa754c4aac47d184663522296c52d08411f3612589428f8b2af424a8ab68f870f6c78a476f91e21dba3ddc35b06ce2ab23d9c3a3285106b645381ac8f5708ec04547a7a55e09441de95768def1cd43958c12854f1bdc15347a38446089442e4533968612545a3452f8a66484410e86dd0a5d1e4624890f08f1f04fc06c478b844a38da3c3c34d06c62bd23c1ca7f2b791a8699386a08edf2fac526474d9c123a141568dec8e970d8c96f410582ce0412226c44d01011c86009869b0e410d3e284834e8e8f011cad3473b87d6589a2d1c59b0e7512ce25994d0828713ec0a1421f974a168a10ac603043d030e0618214849f17f412747438a7206223a0c39d0f451cee2c988928e73156442a473387ca576a38dc71b1cb51ca6069833a8e474aa436a932328751c6e81d82231f310a7e14f8a93132911360ca819d0899192e0c2954c82c326f424f864a82bf1a8c0b0815f1bc5192e32589bc8e1b588c6a446f786ce26941a98aa08dbf034c130436986b60d4c1b48b6c8d473b84846815d1c7914168a590a0874717e4aa992e2867714c413042abab1a278a095c12b025e34e214ece0b133909f632480c9067503b613f827d01da484a110c29d04420e8a153c9a514962caa127c24f25f90a7e5488994844308b41108e2c853b38247ae82271f1d04762ca86a302390a6e153829b053a238c74e429d853e0a7475642a78a0a0a9c7c382ab1d3504960ff812485370a8414d82a31e0515ae2b592028c8336546c284c31b19127636f8641167d031e23b91f9018d121e243849d2a19121e4ec848713b519fe4fb867e8ddb3a8c7de84c71f891bae798913d098e44ca371c0e7117d0cbe007950e85df0bbc19782608dbf126424d89da8d5b0f4409b4079805e01e2071c0e302f51a6636d83428cff19fc24a91448d2f37b42198f1a8d2712ac09b45998ce61662071c10b01c605e22ebc16f01c1168e57884951735031e23a8473018e41ea072c87d0216168c072830086770cec22d81a686b3218c2eb8b6506460d6443146819746122c5ce467f93ee451c5c941858e5e061233cc72d106d192e24589b88c83127c4ea45d9a0e610cc71d45a78b6a185a0c0c1810bd505be0b78169034d166691a851d131202b2226c0a50b310cee0d3833b089916262c485a70bb1186e70080cd1f1d02b63399226815702ac05645d99f423ea22ebcb1516f916267eb8fc91f4915ae7598dab097e36ca055c0ab0b1213542b5458981562eb488144b78b1256b2056c8c9015a441c25b91388b8b3ea46d981fd2011169e26a84bd1f99162694c86508adf4cfc8ac83bc8ad712fc87c43398672275a2abcf951d3a05747004339892a545a10fc0a30672087a298c6010672155c39845138cb622b2262c92f098a398c73544ed948e56ec55744c998de1b84aeb403b807600c469844b58b4e1c6204dc09b10f112ce2598acb1a9512ce1eb83e51a990c162598305140512ce1b089108953139c3f944a387ae34d2247caf32c15120637690c70dd6430a1f1cc2908b90d765ce848d13dd0c161b18a0a848b0ce4182411f90220f8a034c11f00d106c61eb8dbc830f0004358865b0eb200a42c3825704c209540c3854710a615fc0ca818d033a1d243008560830f178c01485870bba196c32f80010d62095c1e788ad030e0e5c084837907a5061e12a865b0eb2197c00086b104ae09840148587115a1aec2f185dd090209140c3916b001a4cac0d8805d11ae3d5c57441878cbe000412285e9169e1ac42f180290b0e196c2ee8257079e22b43ac86bb04c212041be8255091e10e45749211030d09163ac865b0d7600a42c386b1115a095c130848104aa197c2f4824522d6003499581b100ba194c53d42458cbe1ac42f180290b0e196c2ee8257079e22b43ac86bb04c212041be82550bd2123c4d087b52422) (ReplayFast.packedGroup 6 0x41406180210046465a0aac005020a030c06a8029004605544d08bb908ea14cc3da415582aa008c00281071026008408280c301aa05a44d087b526e200840618105004600145dc8b1f0692041c0358029043e179c2f08e5f04ae06ec5bf82550722091c3ed82630f52081c38684cf02d7277471f41698c8a11e20aac1050186008c1e94107820a030c9b880231d110416002802927b6030c0109371020e041413291bf17a257b45e290ad07aa17b48598e45213642941358f80820f095c8df8bc51a0d04160828755000a00a412b95ed108e1a7443b4105800a2d2a061c005018616d4014934f01aa18a4af6875517ba30bc12a40c3800a030c010810510ee4c9c57441058606008408280c3000a4dc401494b715d202e4993869f207e0cb40db82fb05761fe2082c0c3060600840028029296e2ba405c93270d3e21dc81f832d036e0af417d40ef8cde585c43b40878042021c4008917089903a648b820c81874dc40028255267e2f2ca5b851f010b00a45de402180520ff45e094db000a4dc40428021018603a47ab841f0d621b0412b818918a6175413040c387fa536c01486b10d82095c06180eb296e2f04002808500421b144d040eba6561b7a074c0c300520ff45e08005010a008435d9371296e095c362824101ae536c2b880b904322f0c10240c3a96e00a41fe8bc1000a021401086bb0d8a536c9b88255267e107c7ab83d315d202e428a82db04da087205ccbff15f2285c1898ad8810b00a41fe86c10d621aec36294db000a4dc406a808501724cfc23c95830e8a52040278a451822146c2878bb5185208f205cc08500520ff436086bb1782536ca5b80b90e321b5c10e8514817300141fe94db00521aec3608085296e02e412b86b1125a034c10f851e817300a438b871f043e4cac28f408580520ff45e095ed000b4dc4067800507fa536c35d86b10d82021405c90cb04ae1cfc3b386d519e902e69b8845f104a0412042c00500520ff435886bb0d8a2f04a6d80c3019e4dc4042805d041e143c1678bb509f257440cf873f0fa6091c820830d0a3d0216002802907fa2f04401400581724dc4042845f000a167c2bc833e800b4dc4042845f0b6a03a405c800504ae00a40758bc121961a6c3b3856481d74dc4042845f01d202e400285e10aca008c403408581d202e40028257019e115c0828107010a17840758c3b0ac903ae60186ab0d6a245a042c0eb019e03a408381050172001412b80d701aa179c2f08085003a105c05088010d36300c0d388eb0aca1c74496877d0cfa0bb44bb408581ae033c0748105010a041c043825701864dc406a94a5116a009c1a880ef026d03ae06780e9020a041c05c800504ae03aa083c59f003e108a075c5e10bce0204b0b80eb165a1a749938565125a234c1908976820b00a408240e9817203a4083851b2c2d041e07480b90ab24dc4014845f0b6a58c4a14859f1782021c22640e9820e02e42ac825726e2035c06a802901d2117cb18859b0b3e2f044988087010a2aa2074c25701ae035405c8523034e151407494b7020e156400280c300460e041c4825502aa16dc1a886870ddd055616f8979119503a6a5b802301d2041c05c85590a72001412b80c3019e4dc40b4845702aa0cfc0409617032a129c37a835105c61a841a1834f21990556303958101ae035401481a5176e05ac0d38155069e5664393863125be13f45d5416b81ae035401481950a6e15744984169804603a408380b90ab2001412b80c326e2035c22f8923082a148c2a29617033614541e9846f01a60d443f841478be6200a074c25701ae035405c93710ab2051c22f85230a8a104c20a833f02d25874074802700820cb20b4d4b7043a06fa0a3c02927b616d4a14898c820f02e42ac93710052148422f85b525ed02e69b8802908ba11942fb880326e2117423280b9004617dc36a82550476022c42187550476022c2da87210d8d02e6067937119ea536c00f845d08ca17dc01480231006178440340058186202c12b80cf26e2035c06a8023000a02e49249327154a4afc12585d1039616dc0f440b9901600a4083833f02ea2dcc235814702d216dc19291d903d2553405c416981022a92083c80b00520954083816908ca117c389816b282a0de490593be82d351b41c192f8820f202c01481070b6a25dc128833117ae50a2083c45f282a25dc12840058046030c4058257019e4dc406b80d500524d1c12a94b70476022c002823b011652dc9b880d701aa00a402d924908de174412581070ba2016c06b802905c61e042db80870bd5041e0b4816b0ac20b7c1b5883506a217fc22f4005800a05a41ba816b04d209441c1880301720074083897684d3484422f81458b6a50a2083c0d701aa564415e8547100900169a3814516e60b8c16c86710009030e12b80c2820b536c5e084228187008c06b80d504d2041401f9371005245ac12a823b0116210413885b512120a1c0428027020e0cdc92488eb04a2030c35280a30efe50a219bc5b50476022c19b85a3014650a4353877f8ece117219bc56106d60b6a083c2550476022c01f877f020d0a1e2da89090476022c01f916b01ae0354134802929b6506c1b5856904a20b6c19b943a84e3210412a823b0116035c06a8269007e033c9b8845f050e09c4a6d86b70ad109c601f82550476022c9b8845f050e)) (q (ReplayFast.packedGroup 6 0x3ce2211c5d10396008220bc25504863b446fb824b0ba208ec0458c31004208ac79c441582a63b421fac3e50732350a1f9c73f085200021ebc29b05123b449e2802c87330e64a5b8eac879310fc6fb43bf926646021ccc1e907230e2479c438d845637da1c4c2311bed0da61ea95c307da3c7ca228f1886af07fc760434f921a3f120c7c49b254d05de0cb818f02ed03768ba875d00a611a406e83be85fb067417e894e867b4abc1de94d50f4d0cdea2a818686630cc428290c486630cc485d84c321390cc68a584bf21310cb639a873d02fd0c9e12f82550c7e0942192c48121224234373908e863b1d14397873d0cb2261218ac369151e0d5c1b18b2a849f11cc1278474861b1b04358898485f71ac428942ed848e3c8a10bc029042e284a167c029107d0a1e1438231045e3862143cffb045a3882138c42b216e0c74721423d8052302a10bcaff09262bea091c5bb1121026e091809a838b0cfc346899282bb1d5458d410f8bea18aa062c01d001a084406240df889655d203cc2e501bd00e62d8802f054608040ea402d805a043c8384033887e033426f402d838a3f9403c8d8100a200cc7b981fd005e00b483b83df007241b40ae807d0ed21d74a2290732b9a0a1a0aec0791b02057483b403980f2360483b83df038a3f940198f7300720574129410f838a3f9403c8d8100a200cc7b981fd20ee043c83685b307ca00e4a63815d819a38ea087c02d01eb16e403fc3ed2bf501e610b81c51fca00cc7b9807903f609c203cc02d000a00e40198f7300f252d43f2879f0eba00fc83b81c51fca01fc8389445279a41cc11d8c2904b24084112865f210101fe00283f5279501e601f907707aa0f5c11e4039859e41da016cedf005a3604002937120da1344087907c805b3b7c83b81c51fca00cc7b981fd00a200b4212803920da0f9403f4039805a00cc7b9803920fe116414340399dbe00b41769073073e10940e28fe500a200cc7b981fd007241dc0e08e3b019a025c0ae80b10eea1ddc3ad876b01ea01e2176c0331ee61154143402d9dbe00b483982ed20da16e49c187ef07ee0034007907d099a12ec83f8a8320f10bb60e28fe500a200cc7b981fd1dbe41dc1f2807f059f10fc71d402d838a3f9402880331ee607f476f9077005a41b41f2842700ff16cc03f80fd208500b60e28fe500a200cc7b981fd1dbe41dc9c1859707aa0fdc838944520fa00b43fb42bd8cbe169a156c3f501210a1e71d8231210109f623393c684e3008c831426f800a097a136c315279909ae1f38c7c84cb014c1ed95c8838b09541328c9b0396092c2e880212102071471d40218cbe16d401042659c760954121902104ca36040f4822b2101099612a824b193601ac000873f038a420432f886e84c70c7c63b4033821200cc902906c806716ec1328e3b296e3604019908104c6418c2d5826b28963b7a135c127094a41da132d4b71b0238ec019908100a23f940e2c22b02a6408207bc005021d02ce0288732812b48140c340339c760994810822720ca206c32f93db1b02098c831812700664bbc04a81c50b824814836839b09ae41fc38a8c6d20ee176406683e51db2134483e80b308921da43b6875b0ef203dc05840b380a601448388fe509ca02ca134c71508b218a2132c5f90b82098c9ed826520ca262c90e8153240a00340c3943b26aa50a2132c263069250dc16e426384c6099416290651c76089c0c5902084cb4acc131c10921020b1483282331c7509061fb8c6a847b4f2c8384217a6e241b2106c005012107a600281de81ab035444641bf806e37da0d6cc11003a1e5a0d2c72d064d067e19f8c3a832306640c84175867e1df447b416b926a07e40c34169aa421a4a0a6d60b029a07f475c41558122061a039c073138d04c636b950a823716e444841118dde096a083c21d042e164c2fe838f079d04162d882a30d1d03be01485870d662c1c456837881af0c5c1cc409f8d761a42047cdcb09b634e2043d43316f5020e0518514804317cc4804005804600141fa94c916de0f24047803f00524db42db8bc129b6169c9b8808304ae00840c48f571c8252bc62984710e7e487a010c087010600845744087800a0fd4a648b6f0792023c01f802926da16dcae885a70b9e4dc40618657233e0fcc8204083804200141fa94c916de0f24047803f00524db42db95d10b4e173c9b880d504ae021c411875504aa45641de8099298a0e5c04f8083026d030e0b58f76813f1f041e94087800a0fd401485a726e2117c23891590b9e532406b84e9010e00a400283f50d82173c27485a726e2117c23894c916de1a7406b948b013e0ec2043c38f077a026439f833d2915008600283f529922dbc1e4808f007e00a49b685b72ba21a745e082d729b615c42d3937101ae0e34586927d02424654324847708de522c0108465010e1b0439f827d0a4a0b8a043d195231e208ca50875512f22b9428a40218d3a108422d85290d825852002c005020e05a443b802302d252dc0aa8285000a041c40980d70042035401484f70102046c3508195018616dc0778b8f010e536c10f85690359021e35a869d004213dc0028107102620043348086818700840408111296e055414286a10186008c0028107020a01ac014897704de4524afe8e5f272206ec5bf83910fb61e143d48131040e0ab43864169a96e) (q (ReplayFast.packedGroup 6 0xc9c2b79570822f17a4050c0810b9e1b142dd94b703160b1415982cd059617ac0ba83ed04be006c95690cd082e265a040d205296e062c16282b3059a0b2c0e480a1032e1b141a18117038a17a43ac865b08ca06645b981910ab60204356434382720d0a0ccc3592199065e2dd81db001a095ca5b86c504be065c0c583ff00ba29142144197abfa0ffcb0340a18316065c050845e832f065c2dd94b7031606642cd86b708f2581c36283fe833316ec0cc818b08ca117c291819703922e3ca52805d085109ae135847b09b2130489b44bb9646246c0a184d7227902260028088807700ec0c5c65f0b760c7c0c5926303be12d648483b08953048c1d8403b859a0b2c01d86c5227e481478844a389460f943e144a3894634e21cec3c109ba4dd21c2d2111852587449242c3901a3c22160c0cd1df5099e1ce82c28437481477a41e58d8a433201dc2cd059606fc16282b3050a0b041c28ed502a648147588ef5296e45ac698803b1bca003406984a9043a086c191823b1df6112c333839b038e16a406683e523e215f43f287e90f7220bc13381e50f26182434144a9983218042144385859608cc9028de704660b3416581bf05660e143338de0870b0b2c11982b31bc20b3416581bf070a13540e382c102a6095c90282330b5237746f9916b00a2002c006800f01a6133c26284a91be2317c28d8de91bd637b41ef85c908d217bc3a044a9898a1b0c3cb438584660b2ca5b8d0c85830b2c16282298c0e0b0411482331bbd05460a887a307660e14115885e894f08c468b44939a1e1f446aa442780a6109a243c6f10fde00340078a8285db17f417640d78366035a242c5b90e7506d62a681b48903017ca04447f800a54e21c5c5f924ed004e014801281cb0ccc1c5401180220392239c4a912ad11362ac872288670f542434417867e1a62209c5cf27ed0fd619f84b486a70d4c96143e78b1e104c302438f9676228424684f2836b06d4284884c842f125423f8acc828b12fc69d410384be004e00285b526fe004c0819429028a242410b85f9039a0c7c34d84290eaa2f2436b8531130e50ec0c59367001a0074aff41038206000210bc2550bf24dfc0e682470b6a50a434d8914828b051408183210001051620b81cd028a2574aca825526fe091c12183010eaa252436b943b003a1b32081c3f52c6e0954123838f07ce13ec06585f9039a181c3aa84170c42210cac088e704c2173c2f086d72bfa225408195a3042d105e2fc95ec87eb1b14b1b8255071e091c12180050e7e1c041fa943b001a48741f384fb0bf207343038c2b0b4e5604afe8103082b2b745bb43f5ac6e0954123838f0dae1cfa0afc48b16a5056e0af86a31c8e056c77743e7837a00142fc927701b1004e2fc81cd2c624dfc37c87050b0a004a1e4c5b50792197caf695430bea095c39f83d784de00021e4c65f0733095c5e243918bc223521c4c3890d010e36014849928a503e607c88a08713121424c8bae86d3347c6b882231a9d0d5e4ea80a9152909f62de862484d711ec3754215a40a0b7a0ecc2df298a31ba0dfc1bf07223ab20dfc27d1d82085478981d91e6a0e646a183e7037e0da479c85ab1bee112c1d687ed0ee609ac779823313ca3c0a13ec39903b2105c00041d986d23ce41c48f2906d23ce410a8f1307ea06fc8f887e522ea0d5c78f81d922d637dc78c800b17c20fc413e41bf842a06fc78943579e520e341ab83f10b9e1b141e4864f1de60da479c82151e2610f41fa8ead208608941eb43579e323ca41c88ead03b30da479c82151e2610f42d583f50732350c41c87ed0ee6014c01885bb03b237dc066822b046601f4768917f02a60d5a1c8c36907210f261cc8d43071a0f242f585bb1d590f2610086c51de50da66fb841506d20e646a182151e260e3461883c91e5203348b5800d256610cc779800108923c0c1138ed102a64cdc760823b03fe15f2224c30d0e020dd41b8825f129a1cfa219c36925660c0c8bf818b044e3b4220ac3991a860854789838d07aa0f6c2d38f1887930da42e082151e260e3421284330c4e17dc78f4369873208547898f2907ea3ab46a183691de608041e4904305360a240168df70066088c7608ed1048622f21e4c21507923c4a1b4cd43071a08547898f2907ea16cc61884171d822f1402881fd084a15eca634215871a0e646a1821507aa0fb47948f1900a611242268415082e3b046fb80cd2b921da43ae836887130e24756447187ee0002226c21507ee0e640004449873208541fb80010732350c9028ead03fa105c76042158732350c2dc838d1e52085479a83e918d63ab422485eb08fa173c21589c5019a37da215c0cb1129085679485b9071a1b0435882150c2e3c6210ac6c51de610ac9c184250732350c02983df042a3c7c2138df688570e646a185b9071a07fc21542158732350c9c18df7019a115479c83df00a60e3461895c904561da4768875d0f3e085408d8ec0842b508420193cd08ce0b9c11d802d042a03a2224c3991a8616e41c681fd085722447604427812e00ac06680dd29b90e36213842b1e260e3432f8f390732350c79481531bee3b0406680b28857197c20acf391bee48141188eac871b197c79c83991a8610ac77981ff1d820e3420a442b8cbe3ce41cc8d43082e3b040fe8ead0b7637dc9ee82331e05109e768865f071a) (ReplayFast.packedGroup 6 0xe3a083c21716f103b615b81110ce21a2c3578755039e03b4175825506ca02fc32e82510dae55e408340ed84fe03b400e857082231a2c35d86fd0ce2073c1a886ab08521af43778001000a096206ac0d50001038e34581110df21c4419f80e30c2a1a6c14940e382221be41a881110e220cfc38786850d161a341b2876304b206f4aa1846b26ce038c12d814b008e33d2088c6850d16140408886fd06a104c62c381308a0309541b2c23b01161bba12dc00d2a3d0526123955e82230d94876868d25f61b5c088915310fa034c4a441318d96096a088c365029253043aa868d0d0a04c436b833f0d161aac21481110af50d962fa85010d7a0d9434845f58a021af42f9c0050001140634586850be605ec37d833f0a0205fa2f9d1e50d560cfc345868d10fa041c28a41f1864207c41d845eb8e0e1bf413044bba73616d408784c48287050c59184bb059a3cc22ecc3630275175e2e792db2bd5174e1f592e08b8f11ec056923509ce147413045bd9046489a144c0370b562f7a0a0c2e705120502052d2ad01490d36ad1834c8b4700a45aa8029062e0c2c52040dd812e10b406e459f8fd6143a2ccc7272b39165e01d83208b2706f42c2c0050f1d1606978951a897f183c344441b850e37e21c2c3850a290e46215960284d71c7c20d871680db0e44135806d037d0d5e407822b04623a5a14bc357097d0a564a58297037e0a540164297852e20a225fc9d5165e2cfc4f68b3a828b45040df81451a7d0e4613586eb037e12fc795425784ae0e42211c25708450cb612b832c8aff095ca92409b84ae026a224c25708910c3612b830c81ab095c06a40ef84ae03ba0d6c257035903ae12b80ea8afb095c309410184ae0402122c257048915ee12b87908af3095c3e642ef84ae0bba2b8c2570e510cee12b833a815b095c056456d84ae175a2b4c2570b3105be12b816e88e7095c23943d184ae0f421b5c25706d5044e12b81128ac3095c4ab455b84ae30422a2c257164114de12b862c8a67095c2fd453184ae1bda294c25711a5149612b89168a47095c5f7452184ae2c1a289c2571229141612b8b4489fb095c4c744f984ae24b20f5c25703d513de12b86b889e7095c473406584ae019226fc2570e71135e12b85d28527095c149427584ae09d20bfc25702fd134612b8796898b095c39f448784ae1cc223dc2570ce506ae12b81aa888b095c2f9442b84ae1612214c2570b01109e12b857e882f095c2b643f384ae10a21e7c257079d0d4612b835084c3095c13041a784ae069a1e0c2570eae1b542c2413b878223cc09d43c1893604ea166c4d705990d0e9108257107619ca170c2a3037d03a612b86c101d104ae095957a8597049c01042c184ae0fca156c21f0052194a114c2470f65086e12b82c702a61acc36180eb001a00460088320841719243218801043d05660ac80fb152e28b206fc4cf09a206fa04ec2e100760b7202dd33f1852093a021c63d267e0272010cde500423c0402182311d39010e10d80211e02037c698804300b611bc1a1404381be34c4a5b8eb100863bdc2e4805504523a7410587e50eba0f0426e8efb288a3be415680df01ee34c2156ceff110e3bf425780211e0208941c28ec6841700f4010820b1e01010e06f8d3100860ab2114c0df1a620f5410640df8596008478080df02a608a2105d1f11df5037e1058e9d1d62012406f81ff1dc1037e758805100423c046f282c101bd0d660358000841700841058f0086873b1c1158de4859b13540df42cb87ca3bea15ec5b90b9e0fb42f5404380423c040218efb088a3792021cefb00423c040218e9d041708c46f240438086001469883d50196008478092051dea37941158ec702a63ac402882bd01bd010e0108f010086082c6f282311d3a171ca2a420b808600a42dc88910b7200a490295590bd62b442e7842a808700847808ef50b56082c0028d310052032c6f2822b1d8e06dc758804300a23a74a6382bd83fe0124770420b9dea0f940028d30828f004c8bd40219df637940108ef5087e07a469883e5019a095c01082cb1dc234c477a865f00020c340a38255047615f4758886f04961cfa0a3c65f040207fc74e8eb1243a498c437800b20022522010c25726e234c410583ed1dee014c16692051d3a0fdc77f8de5057a06fc9d08ee11df6197c19f95c3178a051c77c8b3108b2061421380210ba22b4215ec20b07ee4dc435e800084174dc469885bf0cbe22449028ad11bca0b3415e90cb1df610ac10542cda6e20f5469882bd1dee0f7c77d42cb8d8a1af486640af940a02bc52f42c58f762cbc1b08a9485670acc1628f990462436a162c22d04663f62159ce131d2608bc72d41e58c7a104cb2741dd800a56520ccc453090d064601481870bd202420c5c4e52bd504760e586cb0c7e0474582411780b6001492540a180760772040c03b238101d6335807500ee26ba024c1090077020491b80a10092064401d818b09a61b1488040a181420642024c03b0322012426d803b022e064426986c5046639920cbc029143d064636281970322045c04082cd246e08cc7354197832202040c582cd246e44220c8c18b059a0b2c89f803b09a20b3408b82331d19045e1628049059a0b2c0f240a189b600ea024c04922e6020608b8c6b0102173c08b831f014200a40c581c91556117c908915904aa))))) (q (q (q (ReplayFast.packedGroup 6 0x197c43895ef05810d662538da086af13546cf411f82a6047a17bc2010cbe16d40f49429078d0a764728f8e85030ef4ab84259803a0314140424f8fd61e9493e41eb9106126455141e98c3e097c0eec16100521c2437f839082c317cc01486ff02c257bc26241618b6a1c54069833f0dfe18640ee84c504ae491c429839681a7197c1eb81eb0b6a1c5437f870f098a145c28683f105ee07a4aa1855902c225aca24943701a608820b0c5b52a86115c0b0824f05d9058612c864902c226c407d8033286e4f8414e41e98c5e181c0279581012607a401942f78b6a157caa141eb8e121bfc215865f2c0507a66be8fe71411067641b8a5e831b0f448cb835903d2363a090c38700c646140ce818d0ba2072c1dc92b903f218fc09082f7078a0d5c2dd92050cc207ac35d904086af018c1dc918506ad0f161dc8029230a17a434843b9a30a0f5c1dc886f00c64ae412584c48773018c1dc85bb235e481409082f72572092c36086bb230a0e1c019819d031a17440e581eb2c1d0ee6031846f230a26821c3c0632572092c08b918527020e1c160886f08de26821c3c063230a4e041abc46f0cbe2682195c3f109d105b69b8847080eb059c0b681a680e719ac03a8073142d06c60d8910e84ff1b04358827e86530d5c4078eab04463b3a188c42118a6149c2979176861754fcaad42ff80520af2157c37d0a2909a66e084691b79055e2488310828f0aeca6641038f0e52fa06ec79f0f724ec499740cd8cbe1122058cded1e12112c793406b88be3d5c05b40339dd2378c0358d2f00664dc4771406b80d63bc417f8033240a3b8a035c0dd0cbe033403580331dc6570c773842d08e2197cae18ee7012e481474d85b900562244757805103fa57243b68779044602c41168ec51dc2004c9a79429089a09a44f585411ddd03760198ee3240a3a6c32f83e907be3bb4772848504463b1400993c3253900ce06e8ef103d234bc0ab864d02063a6c6f1822300663b140a38eae8207037477881e902ae19346f1800125661124770822702063b1206ec43d061634bc1f285ab10721f940ab86070c9a0ea41578e9b22d616ec1e8800d1bc609141158ee51d8a037402d82ed1dce2ee402e82c0855f34bc1d482af045e3b82185c1570c9a09ba0abcde302ae3b141158ef10cbe088c74d92b307a211241138ee082af0c2c69783a902ae3a6c157822d1dc1055e1858d2f019a0f9421f83a90b76054c000916b1d5e061c006824501a63b9402d81571dce4844a0a86e109890c2ea5b81e91de20bfe1188e9a85bb1c1413042af85fe3b1415782251de10abe16e82af00d600041868715088d0bfe16e82af03a23b8c0a98eaf03fa0c2c17f8ef10b6a50a49a78715084a4354821832b05290c2e77183e51dd10bfe1188de285bb01ac32f81871de208940a98ec4855f01ac12dc6bb000109162e782ae846b1abc2f586850d161bba0c0c5bb0142060201bc037006200f4687414b81be2d7a07fc0ff02960f6207fcd47295234a207ec0fd01fe28120d8c25b07ca06c210bc22100261eba0f6c1531059056e0ad80b6813f198432d85dd035a00a42c388ad0bc6027c32f81090052161c13086d903da04d41bc851483db098409a8303048a180442283dc813f0c0c09a80290cc2196c2f181ad0b0e177413086d9013e07b410b85e90d221aec11a82f505ba4e0416d42358bd20c0c01486910bba04d4330865b0bc606b42c382610db2027c10b92830e9217fc3d2859e842f151c4298245033a0c9a0f6c09f0052161c2ee85e30cb619840d682610db204d4181825503da151c4298245070d07b62f48303013e17742f1865b0cc206b4130813503da054c24082550cc25814021852512aa0cf20f6c5e900521a442c385dd0bc61b6417f859e813f178c2f4865f169e027c0a991af24c6456400591710409027e32d8029035a0c0c04f85e90d221aec2f186610122061c04a8c6128ca085a04fc0290bd2027c32d80290b0e22b433082610bc60f149029263066d06b601485e90122196c39a82c0826b04d40148587035a09d434f8396838b00a42c3865f132506b61ba865f038904d62c9825e822b002c00a82350ec9035e29381ac816f56fc5038a87022a02dc09a8303155e0eec0838ac725da2adca1981ed136e035c5618bd30c6a0c84027854a81af02dc09a8303155e0eec08381ed136e035c563411583da26dc09a8303016e2b1c55792ed156e0eec08a810683db04d418180b7158e19545574135ab7e281c557832906162abc50380b7158e041c24f88310f8a26dc08ac50d15862a1c06bc1150e9e035c18b87db286604d4270854b03da0ee402795fc865302dc5638329093e17cc4db4329955e56fc503830b87760c5c54340b7865202dc560863d155e00a44db88b90bd22adc24d88992b4613b44568a870d3e0c2c54f4329865217a455b43298a16281a05bc029136e02dc2468aaf0ea62a1c1948a06895b1dec262446b8c1e1d2a1e8d4b700010e3e257927d235103fe07d80ff145503f607d80fd1529046625691df07a2005c08c907b06010dbe362818685c33494687822f1a2d0ade75384db1fa50a86a9b84f5033a5812149c5b1115509fe13086d90ab503c6014858701e254cc31c818e84b743dc87283df1b65085e16f836f090d063e239856109a214d4273852a82970a841704111831e) (ReplayFast.packedGroup 6 0x108c1d8429b803e432a0abc157005214b20e2c3030002481463082e3053602a40e241f98b7217449d181f8838b48140e2842105c107160e2825e851b1be414641ad84be161c0d6827483eb095c00041f383e6017c0fa42798a3a10a211fc5b52a8612ea0cbc25f15fe065c284859324ce2a2a09cc65b02720b020ddc58b0b3617dc15a411789ca574c62f40598052161c35988ac80af0ecc118878a807f083401f94b71fb100fe01f8023218d00fe01f83fb07fa11e201fc1d1041a0f5401f808900ae016408b901f1fb207ec9b891091c82410c15982850615059669484db1aad058644895f2817b45641d8401f82c21af40b084452c62058400281650b6a004c01487010d660fcc28281bb05fe565412a8321248e02f418083992b860d9411f83af003e09e20ddc16502c21b1438a8255017e11fca20814282cb059419f8161088a06ec18e416582c200a4222880302c20c0c2da80290c0e05942f086b30a4618bc049829f004228242ba8d7c853f00140b28013255a484c153416582c2001401494890731058618e816502c20d4c3928093063a05940b087252b02004c00292ad24260d4c15380290c0e008414f86f906a235f42ce8a08853f059418e8013000a4ab4909835302c21c94153802102121c6c26c829e82cb0014238831d06aa004c00292ad24ba1c2c380842b0e220d4c0b281610b6a0d2c22085f72a650d5618e835302ca0584002897306ed0d4e18e804f0b6a00142f082c10e6a148a1a5c45d07910c7618e8029000a16d497b82c082cb00140b2430b80ea46f214ac3cb079a1654ae941a58cf207740d241ab890201d40494159852a056415181aa85db142c53a42eb884a2562167c6f50989074e21b81d30221092612491f8803b007437142a5914613a411282311c65037606d82e701b90a363aa849e84cf070c133428b8a4a116a13bc65f06d509ae01d84f484af17a4106423580920f42103c65b05d907c65b583e68377179c12b41af86060f72080c101298106ae14682a51d31059e20780c682bb432c18686b10a2505660df802d05160a520abc3b702ae10c2087c10f0b26043c01481590aa612443e241598a9e02da087c10f055a14e42c3867f0c7a056436a8757264210640ae81ab0b6e0f042c7415d8eae197c38b415982b2126c24b854d172905660ac8551092227ba0acc54d13f104ce5ed92af030d043e0998029021e124424c88728267043c248849b0a7627d2087c10f0a762e42087c497092a14f44f58029174102e6123821d0da60982054c30b2a8e2b5a052c13314e202945398a53037602a405b9349256a1f74419860f0b3211aa054c0a514e6153405481bd0172294c0998a7108c610b453540c586da06bc2aa860f097e1c9c92240b9814a29cc099860f14e102960528a5f14a604cc53885070696499c09a80b6815304cc53895df135d029606280a90d1a0292054ca53015202dc099889d06c202e43038443021e16d416740b9817229240ae83710149054613b89708153054405b868d145a024c0ac80a906ce0082054c0b70d1a05640498713135e02dc054854f1be5054609989af017229240a880b714e21d540b3834906e24a6c29c81df04d5059e0998be5017229240a880b70dae2f3c29c87bf14a5054636b837301c64d0c47a801303bd02e605c80c581c604d43aa8133113a02941ba8a5324d229bc29d943310ae21dc29b8be4817302dc2a7813314e20d5494d89af016e029444e853714a621dc93340a5814a28b450b81d30266294c12f825501720d6c0a88023018a023405b415182123dd2062ca2d14a60d6c0998a710ea202e41c987df0faa285c0e980c52722192423b8bf308021b2436a848314dd03160848f8e814b042409980b9145a285c0e980a5073228b450b81d301720294062889d04aa08d41a4813314e2294c3a883930fbe46dc0a88649290214e40dd93912b1d0546190869f0eaa095412f80bf076207c427c94d905d609ac0a881bd02ce069a062c3210d3e1d541a4813314e2294c3a880b907261f5c3e78255145a08240db824701d62fcc06286d514920d4c53740a5869204cc5388a530ea20e4c3ed87a904be285c05289a11f0a06dc3058f3f1bfe097c7be8005040e000402884a5270a3dda052c0a500260774388893d1f0613547c341338bd200a40398a5f14a626bc44e85070936568c44c8133013e2ba451284ed0d3e18fc456449380a64d921fcc2ad2bfa19fa052c65f0149043e5388a6b07f2294a052c25f102616fcaa1939b021e131400280010b7e1114313401f803e007400686f3000a0292170c2e1092608c41168da08a17464499545018b6216b489844f580820002274ce8f04464152270c5fd0c020fca24fc68b0e4112362ef85e4804b00940c644798ac64b1222bc3ed0bad00de01b86bf1a9600ac701444d8eaa210c130426b84d60e02224d43316f910fe31f863b0c7a2d5cab9442d800a478a210c65f06190f6633f964f0ca50f1600784d083eb47e40fa8478877300144f3400383fe04bc173831b0f8e1f2c3dc8771000631f2195d36f0b2a0cac62f80610ad90e1e2e784e507e2317c1e580172442163433b960709890d662e7832a85ef001491c42dd8df20b7208fc1d106062b741ac811f0cbe0bdc000886f061a1aec5e7411f83a2080408f8adc86b308040e88add06b2)) (q (ReplayFast.packedGroup 6 0xfc34e856081bf198432d86b3007d019e033846f01be0a6c23c8225029608c4713416589f215142b2403f826e050c23d82610a3a05a2012c1e103b207f401f80250d8a008c6d68a890b89009601f81e120820094223809104920a3c55f865b0cc20cbc0b2403f83b207f40f0803f07aa07ec1068b1283f703dc0a6838700ab0c740d8403f83f6076401f81fd00aa1b141378b1280ab07f432d866100aa008c5894055853600f416681fd03c203dc0a6847b070e09a426d8d411a7e34d421e91f10b9201545d887e508d21d741ce8d3684d300f46de8dd91bae172402a843d23e22ec43f282690eba0e7201fc1fb03b207840199041004a024412484db070e061c32d86610cbe09ec01f90a9065e10f42398bb108d242c20fdc1d903fa0acc07b808e83b3076436280de83b349fc01941658ac21344273827881bf037c15b8fa281231fcc15d81d901220c1c106816506a207ec6ae84db1a55059618381650b890c1e10081ff1d2905960b281d583f6359a048c7f3057607640198249012207520ecc1d9006609ec26d828e857749f4257854683b31fcc0ec82df0cd907661c784af03b21434281428f804a0ff455f427b804a09ec1fe8d94849300cc00281d5957e136c18341818d8a06020b0c29b0b6a05820e5c10d097a1354166912526de06c207ec0fd004106ae10880ea816f029407d80b68337565c32841958a12021a097d3810139026e04d80ea8217133426581be81eb0dc45f940a1862600ca03fc35b0fcd01e62c4833080eb065417a82df08a10186a55808d0d8a095412f835900c205bc63086bb013e0e1c198406180c2032490b4063853605b202fc29b069500be1ad8e84803b16940864003821a1694086807b000631841fd8001003a018c02f8075058e46f200ec01d18c250f47df83fb1b8a00bc03f82c70d7a2f8c3c491af225641d403c912080ff31841fd8000803b007427d834a803b011c16381cb2882042c20b824909f600740cd400380f6000c086402d8102347a008c3ef0001000e2dc8c6100220a1416882c705aa0aec9b88003201e06346e2912b20ea3efc01c82e70f2a1e7c201807f2215000e6309371005a03d40018d8b1abe35ec6da8d4f1a3e0b9c01a8403081a4e3a001d16d01423df47a38f6d0c66000a050c5b103aa1e6c3b880a11fd62dc480540a18b6207543cc87c90f361dc43ca875d014204bc5b88c0120dd02862d8836721461fd427f91a6805b4dc42dc90b91b96404c0168fc522da04bc60087cb0ee257ec1ea8c7c80230a3c359801080f7043403d81ab01410dee1909595060106ae14781ab0d660b1c008c047002106ae14791850ba20b1c0d540a180f6043414780a105361eba147d37118c2000203dc10d240a04349b88255021a0decaf9828f07320a64a49820100f50e66af9828f0532090c75f437b86f63a8c1ad8fc50d8a134c7df437b84aa0e641bd835b0d8a57e41db81fd09a6372a1dbc4d320250e66121838b8536147a1bdc3231a710bbe177837a86473a8c0fe8eb6859f0034a8a4299944642da147c5b90cbe0ad41fb8890839b05fc000410d853240f40e6835b064604342da9429269e0a3c1f190d5048e1b5c226410d821a0b3c7cf43238716095c1918186871704347cf829b059f0b3c87a43238532054c81e42cf8462398214cc10d1f3e088c73042958b9a172c28993fc851f197c37290f70536425c0868f9f0e121bfc1378da9005e080408286630cca0b3c87785bd0565068e00f825e821b068c14a828f20ce043406581a30092425ca3790f705323ffc17388850f7a1dc496a94b71b510a66147810d05ee5654084826324c50a3e14781a2852b50f4784410d821a097a0d1ce61219204340d190f504be004c113903c834708cc864410d8092197c87a8e61045640f40a994b7012902060868081240a00ec0eb8da9261a023a0a2c4db1b95043614d80232921037e06f81a31d3d03feb00845908aa109414d839918c203fc1db8299021a051419191430b6207543ca9175052a088c26c8d74852b34fc6968f2d0be2119c205818b1a750516b008c610532116414a814503170fac0c542958bf2004c22a887f253904361f5960108b211546eb81bf0982373c11184e51af2540c14a838b001a043214cc3b707320a646e582231af2004c02d83f70cbe279a14cc3b72c0231848a1839908b2115414c83239b7e136469b4299828a0a6c07f85b103aa1e548ba87b9084a025c1e484d91b72371c1e084691e5a10242038d750bda144442295d706460a646bf43c9812e051414d80ff0b6207543ca9175084a34e469a84691e5a101c696851100b6575c16f8ada878345d43cf8d911b8e358c2348403080e0b9c28895d71afd0edeb008c6108b23dba1cccc612c02349c22c8d2309b23432159cb85056643dc2698f08843b138410e4393a35e15c41284383ac6a09ea19dc24706750dce301838286b71af435d81f506b5031652e80c514050db6292845e86d7168c0cb436787c20fa4851435b8d761af41eb415b8876056a1aac97b1b910d4e00a805c86a305946a54121813e0482140c5cf00520954140832686974dc4000415580524e0c0aa431d89b6128a185c317032d0ad614d800082fb05f416e42b381be2e1206bd18f05e6035c2bc42a78986370a14dc65f0536097a14fc81706f90a6e14d80290026) (q (ReplayFast.packedGroup 6 0xb6002802d00c600145a78d8a80c70014031810d012e366c05a8dc9022b08cc00840b5802635c41138010812f0104014808f084a18446e486290d3e1412047c2852086353c16982d1011d018e0028063012e250405a4097803e095405f8097022a54e4a004115805206dc0d780b5805a362a04bcdc91ae208ac0084063800a0cfc6cd81091a9e0434014835b1b960aa482184cf084a471411f8dc48083010404b829b0a3e025c14d80410052065c03d83a9019600443d7802302a641aca4980630d8a086c225823106460144afc94e9025202d204bc0410052065c04b851f01b7054c06d40978052065c02080050113007c0148160808300a4020801f002617049598909095101060028029032e0954024835b02120004aca878f037a01043aa804f011245ac16086b1001a1b5c05c408980221e0c04b82b918ee168a020c049005209540cb801102f61e0c121817f0b461a7c42981152b2a0104044417fa16e08cc843417b805204240cb807b009250f415c837d02f6168c5a8417b8c46151c17b959481b70014af94097a54642da015c679030a0cfc1e785d1076100869b8802b00420ad47cb402180563e4c9b88d4902f60d6c04b802b1f264dc46a485b902fe57ec06d861b004204a417f89ac82ff00ac7c98f9909963e520bdc3e91f1d025e1ea83ed012e3e5406dcf8f00563e4c9b88d491c02186c06d81991f220d6c25c8f9881b73e2c7c684a1034219347a081b71e89025e0158f9309960d6c7cc402ba70a3184015845902fd00ae35d8f9918c200849b88d491f2e00ac2298f9502f6155c38f86e714161b140938f748057318401093711a9200ac7c886bb098e3e62015cf971f1a17bc700802b17c2119c0c588ed1f1d00ae0dd8e011f1a025c01587fb0ffa1d7c0d180db1ed612bc26e84e51f160fdca8a800b03863d048d383df1f1d070e7cb8e0108de08ac7aa41bb80a2014c7a0825d1f15068e7c6839f0ec2070c0e385831e823dac12e84af1f16137414e83c282ff3e5401084cd1f26008426c86bb1f3105f624d802e82e70ab4017403f807e58f20b4c0290b0e13843a44035806a00ac6a7413989b63a8a098cfc3226241ac0f1411389b60432017c02f04a9018e4048f46805f00bc0314103a25208c47df40638bd2197c28f810300c600a42c3825702720b3c10e410380c60ea403d82570052161c09c863f05821dec08185e306b6044c28581c5210d044e32f851e80c700a42c3865f04ae095431f813905821dec03181870103090c28f40638cbe018c18f83790f5d018e32f802900220264040851f2422240c22f8072808f205490a402f809216ec902833724c6054c08482350052161c17d86b104ea00bc4cf812106f900be32f878280230d6c0088e7f008e3a12008c0110d760e1c0bf40119cda00bc704806300221aec3628e851c86044c07b8d1e82270f6c249402f805e00449c0816880c7044c03180f71cfd044e0318d1f026205f472181271bda382472180111cfe1aec74286c10d62044c71c817f09aa3a04af3817282ff206400841739cfe073c360867b0b8e1bd43d741138d763a141518201002200c41d48bf50cce041426a882b0dca3a0419585c71cda0f6c09290431c3a10940bf809f02e6044c72886e91d0505fe070900082fb018c3628e7e82d3136c6f641318092347c7218127270237b2031c02f008f133c008c0111cfe011c6f6835b09a63a12023ce6100c6011c8b540638006398400e80630f5d004635d8e610022090470440119d0a39840088e7d18c2131c6f640119cc231840e883f71d0a01ec6f688c30f2a5454007874d0f32004425784e70cf6575c9b88d1f0016317c73680530f9216e42d886c10d8a390c09388ab0636032c1728283235a0d94098401187ee54540058c5f1cda1ee40e88c611bda16c471c80110cce221474184d905ca3a040cc8e730bde099c8d78e1c829716e41fb850b0989035612a82470592035437e8bf281ab0b2412a8247186613da038c3612b45017e2ec8136802301c406a96010c3e097c038801101aa580430f845500c64df414d82df00be16fc0098005255a25cc0a585a108a2192a0a5c0131142114411040d58cbe018c038829b002211b43aa839080e3197c2a4829b00220b7c02f85bf0752164497b86290aba50a422c81a300e208e4450822100f6306c1bf8ae30a7e2b7a038c1a30c5211642df942925ee0a6c00882df00be01c4a598341062a05ec1108433052d01c62a4929c8023197c008816904ee01c2008c0d50cbe570c00f805f053611dc00890e70e220e8c1108339075e052c21740118a62007c2c385bf053609f4aa681bb02fe00420b4c0d50cbe007c2c3805f0b7e0a6c873871117ee08842fc822902f9035632f80d4826f22c41ae40d58b7e0a6c1da80d50e2214c4aa681cc81ab0a6c16c92b701aa161c02f85bf00e2186424e817d0452088206ac05f0b7e0a6c00983a5076a4adc956813705b20354196807104420b743b188a081ab16fc1da9595255a0a6c06a414b8ba6004202fc14b18c2017a0a5c29b06b6056209bc459003e00a438885c312e60a7a08cc5b92ab2131206fd33f03e5019e03d93f5032d00fe26d84c31e410096012927900ce174424081370286037c361814b05e64c9c01f824b2002046400b851b08ea0d0a0a5c6c3026e48548d7824b002e) (ReplayFast.packedGroup 6 0x1af412a80090536000c00e8fc3000a3f142d4851f04863d1c008802d0d8a53a2016c25500120a6c001801d1f863f142d4851f04863d1c00880030012001401482bd0d8a18ca008c003000a00746a78051047600a40088035019600b403e87690f3e4f3415e8faa805b002414d8003003a00146a780cb021a3034a6f80811e8d007602480088007074410b802d00120074362801107521af414d81d1000620440858102805b14e40148011000a00741d4807b00120bfc181804104aa4cfc3c781a9046212dc21a8066803b0074212810d0012001414d804100221d0c7ab844b0a6619449c6883d01b246dc0d4958e803b043401e8009000a0a6c35e850103a200741d687ed0f3a0044111802d00620b1c118904b02a604c2018c00500121e3c0de825503a20a6c1bb86b30d8606ac28f402d83a2085a00ec009000a1b1414d87a104620042004c009005200b40db85d12c060072016c009005206dc00f801d807e147a004c01d021a00c40318055000a000402980091abe00b46e380391b960a8c2b987950f3e01341368db4809b001419582a68073001412d402d8012018c016800500021aec0028001003a025a004c03100a600740028009009a000435d81b100721e543dc879f00520f5416b8089021a0f6c038806f007a018c02a803f00825654429806120de051c10b40618282199c173810510b6079a004c01d021a018c018800500020154030801101260a142b9879b00e201340378053025a00f40e080f3007e0e6c020822d0462085c328819b05aa20f43c68097150a029c0048162812f0f54002802905ae072a044c01d021a01341ed80050002402c35d83872026130c806404d803a043401885b300c6001400080530196022435d90130546468c261804d02c255aa044c01d021a00c42d9803d00c60154002800100e2014c02080290196094c02895e5084a01f414283090c221da4049879f026a01842018629221900c612a803f000a000435d806300aa00740868029047602247a3803107e20b5c9b78c38806300fc0028d4f00a200740868031019612cca288faa8113001400e810d007e000435d8fc500aa092c26a8c391f821b042e34063807e001404495f30532018c2378f5e80c7164c0708055807e01c400e80530082001405a8593018a01540318611012e02240ee82eb1611018e10c806315d101560298071003e0152062c0b500a601c401f80d3000a0004014801f002618640ee862104aa08ec045828d02ba00aa05ac00500021084029807100ab034c01fc5bb021201540e48071003a014c002802900024e048b584fb2b2a002c006803f024617449319001003e09fc2628623012e3d5c3be8999069900fe00280010d7600a42dd8245270200740868053019602d469c8c231e2a06fc75b84a32ad616bc0ff8125298e3b5c34b803f19fe0b0a05ac00500021aec0298071024e372c00e811280ab01c400e810d00a600140148055018a02d42dd8001270245ac12286bb012e5654008845f00160a243f68773019a036c093814481b700740868053000a032c69c8f151d6e07fc13240cd8b7604240e480050ba2498c80082c12506188c36c8636816b031405a40af803e02ba062c1c90052042402780c50c3215f414a80b0818b02c4084804f00e20074029800505a204ac262870308c9015600e80550219019600281bd28fe4ab40324055800a00a41ad93810b760004122805480e30104002859300e20334000825509f60314ac091690e9e1c9c3188a5508ee4a84200851914b103360388593140501c603880cd0a0e0454ad140cd8b2656040208005000213ec2c040c5803a043403883ab014902d600f8029015f4ff4327407180e202bc2c980050692000427d80412b460312038c0af0b2601c400e835b27020c145ac40af80e202bc058c255017e0724002835b22d64e0408485bb034a002c0069595009e02743aa83cf0726174442940af803a0434038946f287a00fc05780a5000a00048b58109070e0034066804f2bfa017426240af80e251bca1e8593084a00740868011015e007c05884db1c8101c62c98005000213ec0148071011257cc0db851e80e327fc0388a12803b001400080db0b7200741d4807b00a6001401480cb07ee1aec4489205118e04a405a8d4f1e8e4b543b480dd1eda565442986ed0992046205ac3a900f61aec1fb80290b72224490288c70252001405a83f7240a00a42dc88910d760ea403d80cb02f6404c02888ab0a02004c1a7417b819616c4455804d00a255ac263816198be4032094c005019634e47518eb7037e014414940dba40a014c00e80050256036c751801104463b2c00980d281b71aec1d4807b000a049c05ac0ff016a0042069c097000a0044a4982312a8102d60029490812f00141aa401d875205b400e405380a6025c0098005000200a41ad815d061a16d4069802a812f1ed4902810d06b602d485c4053800a362c0b6810d00020fc4851805306b6007c85b83d52172010406586112aea025c05ad38109b600ca04bc0db0ce9023e18b860c80c70014aca8853000a174401483d52c06048c0db8438805b0014031802d240a524a031c02d240a004c1b4402d80c600140868041005a007c6e480971b160e5c308860f011e05d418c409780c60014016801f1b9204340208321050a00ec6a786112085)))) (q (q (ReplayFast.packedGroup 6 0x4a14004404d800a000400980070d62007c27c87e10296119201cc02b000e001400086b10026007c01c85d50582168427c86d724221f8201cc005000200a41d3806700561b0471a83590baa0b0419a857f06fa0ccc4af80bc805700a4001802b00c200e471a8388807300e4030802900060d8c71a95b08073018401580290026007c002800109f6000c0269085211e0f7c01c4061805600a4009801f000a000427d8003057a0184026908f21060f9401cc0390c1e1122030c029000a000412285bb0b9e019400e876e805700a4002800105ae004c35d800311ea1b5c01582bd022e1f8c0f581bd02f2478c10f402b800a000435d8013005223d436b8737003e13ec00183f92bfa05e4ad8807b247d004e002800100520c340ee8012803f001400086bb005214e4015834900c201bc00f85b50b4e192c02d406f80560d2403f833f000601bc03882ac80df14e4015807f0b26000c014806f0fb101fe00280010d7600ac1a485390e3e00ac002800128fe265c2ea86b10d8246b4158406180560d2429c80050002004c030947f07a648142dd944b08ca056a030c02b069214e400280010d76004c192871f000600a41c4872500de018203dc349000a000435d8003005207ac4cb801f033d01ae001802900d63ff2038c539000a000435d85930ffe152a015c539000a00040388013005605b40378189014a01ec03e80072896013439282cb02b501f6002800107e205b41ea8003005200dc03f8255267e02144d080c3036e46041d68d6507421f94118875d1e7e03447bc407b8bce00ae00280010a72004c0388003005616e4232810e8057001400080290026000c44882452ab20fe4232920514ea052c20a40138d7600a400f801302ba0c342da802a80e3001429c8001000600a40cb849900f61a547fe80710b6a019a03dc0050002000c01483f100de033c72f4071800600a429686951ffa11942dc806680df007c0b6846480d70e34001405b800600a402d95fd14ed019e01482d7048a2fea031c0050196018c1188d93103e3fca031c0050196351c40f8f3e80c313ec0018029020e1edc5bf405b800600a406588952bfa015e18b95b0806709c405b803280ab000c00288a507be0932029c005159d0046002890f002101460288abf09860d6c101864080a30d6c0288d9503aa355a028cff507050136028804d1a920d6c097810880a301346a482bf06b6234402692051a91013602681d105c101360268d9703a20f1c14d85b50cbe0d6c9a794291b4607a41ab404d83a2129c6d0829b1b06047c1ad80ff000101061d980570c3900fe04980fc807300fc0188a670a1206345f68b7b032a1edc1dd854d0a762af45d18ba1007206b495286d5077254e405f80e8807f299c1858b7a80732dec04383bb0a9a14ec0878ba325562e82018c039157a0c0c5bd92870fbe46dc018803f167e0dd453381b5174500fe01c8abd06062dec94387df236e1d4c01883490536299c3d881b505d247dc5d1810f17421d54071882480730c0c2a7819514cd00c601f8ba314ce00c414d83030d1a00e201fca67060614242a6808680632cfc53386bd16f600fc0188ba2807f0a6c18180398e3e14e40ca403186be4d0200ec03f003a004c01485b509690076142803f007a00c401c80052b2a4ab4080801c80730f4c00282e1000601fc02083e5009a00e47d3404d845e08b47344041800a0b8406580412bca0a1a020c3d3000a0b840658c0d007235940208f4c8073001417082330836380c0ff8038803b0d6c00e4041a9be3e9a018c03d007e001428a83d315ba001401481970002565495681010006214c018890502ea125402d8ae907d647fa01ec04d05361454103835b007a0c7c0029595255a040419f82550d661b0c160833b0db6010404e404d807a0a6c28a831f000a4ab419f825501324a041098800807b0a6c0028515063e00fcaca92ad020200a401e805b04aa175404c8477042608441608311057a1b5c8ff403d8536001428a831f2b2a4ab4080800306b6081c12a82c10d661b0c19d82ad013a512401e4041a892087201fc03f0052224400f81530a2900fe2da858b0176145201ec5a500b900c60148197005b000c24c8b4e803b1d1c1714007805a498c0168597021216140de802d000e007401482d1009e0dc412a920501320ec4908890308be01ac57480a501f600ca016c109000a565415c8262800f00140189595255a00b415c813f01b206f41be800712a207b417c4007800a04fc06c81a9000e00c4014834903a200f429c825500020c6427d84ef0aee48fc41087ad007e15bc10482370c1e0daa01fc0030052241411e85a3061e057a01ec007003a48140c4846515d100e600180cb0165001e01885bb003a000c002802906920954a1e920500021e3c12284fb037a4cfc1be803508be159c5bf92a9000d00d60148005000216ec122933f22d6003400580bf240a0d6caca80cd06e6107c1079040806300ec016c00506890046008909e803b00a405792ef053600140ee897325de17040e4801d02121c2c38085c103922424afe85a109ae17dc279401d85361c0400f800300520ab4ad8800912121132004c003005229dc00480a11141004600280cb1b26537c7f94009800600a407c40038012012400180090d7a3f14008807b003a085c10d8138803b0e2c00440118012) (ReplayFast.packedGroup 6 0x4e14030403f8ba245ac2dd800d007d002e03184b080073454001800b240a3612001c00313f5002e00580031b25002e0058d9109aa019a005c0411b16096c6ca84cf031a01cc68a800b1b12150c1958d8680830ea4032864080170ea40208073252e054c02280410c0e479432080e70146002c5a48069077d01ce1d48065252101060208d1480cf01946ca4041845635a2016c041054a13545f44007800e01cc0334007800e00b40334007800e05f45ba40738bd200b2030c06117d1018e32f806280e318f402c406f890a115a035c5e903c9019e017801080cb1af412d4063803207c2030c32909b6010202fd15901bd016e32f85e900731b142f186c10d6203dc63081870ba21aec01c805f08be14940098061007a006c21384812702016c049837d05b50186582863f023a0bd4941939503ed017e01c8c610bc61b0407b81870ba21aec02f95e707ea17442b3848100b5017e2f186b101ee31840c385d1023a0bf401e856700b704840b7403998c2016c2f186c101ee061c2e886bb08ca00a42b580e701e2047401c405b9eae109436285dd0bc63a240c8809f087e512401f40038006077a02bc00300bd0156001813680a7000c05440518006074a027c00307b10016002848c809b00140c9403f800a09fa01ec005095900e6002818e806f000c0884035800604ea019c00505f500c60018326805b000c155402b800610da014c00300e5009e0028520803f0014555401d8006249a00dc0051159006600286d8802700143a440118006097a005c005004d002600189c6800f000c4ef40058f560952001c005011a002414d8003000a00a495680070026065c02482550476022c24c800b0032006c008841d0a29006e0018029032e1264005848b00120c0c5808b172866486441340198026001c4b74011801200a400981970c1e000c245800711de56041818011072a2bea008c0130052000c0cb84990016095411d808b00224cfa009c0090d8a002402480130032006c12a8009000e0a6c1c0851500121acc361800504861384123802b06f5006e00486b30d86001c00e801b04aa06ac1be401b800a0064004801d0026001c956841c8023179c00486b3000a09542e78007186a091c27082c10db61b64489837d0021004e0058005001200a40c0801301260024163801c80270024002800b0052060435e801306060092008c01106f5004e0048005001600a40c08bc105ae0064003800305fe16e408d847d17f60fcc1fc87d90522004c163895300120a6c02a40138012001435986c3000e0dec1778320800f002402480090536004c00880070a2a0014aca80090052052412a81b706422fcc39a872b0da20c0412c80b8802300440044013800e00244a68255017e325c1bb82c90026484423b801b0e060fca00dc0090536000c23087ff0559004e0048255017e001c4a6825106ee0b241638c970d8a002401486b307e613e43be811b0285001e00292ad00120a6c00180290dae004c12a878f080a1d5447a800701ea192412386470c8605442c7801b0b72082c2f38825001656d4102401b8d8a0022009c6d7000a4ab400480ed244a03541a3400b801200a401880090606000c014800b14ee56c40d995ad0fbe46dc2458003055a00a409e80130712164cad88a77003647dc5cc401b95720024181855909be024c53687b6802700a400181b514ed004601d803c8017002c004803b007a09542ea82c7063e0264072856e80170014a3f82c5007e0014a3f800907020ddc36b85d517e5002600f800500021aec00880070b76512c00d800907e2033caca916b001605b40098003005a02c4042845f08ca58e4066848e803f004400380130372001400080110b76095400483f1019e512c0b68013003e117c2328c1f0069007e00880070b760014a25801b001200041f88013177200ca008c009000a00041f880cf001205b40098005003e26847448153002201f44998050802300241ea801302da3a24002803700021aec3f380c3075a1fb43b9801113fa0fc400180cb0e66018c70d401f803e00b6004816d0026000c0148e5f08be0014aca800104aa1e3c48284e30d621b040298c770a4a491c015c4271001007e002800100120fc40b680130006006404286b10d82117c2928801003e0e1428a8207084d007e00280010012004c36086b104aa006400f86db03560b049238a74803f00242f080190b260ddc004800500020df435885e70a51004600280010d76004c004816d0fce35940084009803e00240028001005216ec522824500b5007e0048029003e0af423e805a803f00240148003003e29dc02b806a803f00b4004802b003e00a400981b7000600140148439011e0672016c02b003e03040048005000200a435880130d76059c0db85d504aa016c2b781ef06b2317c03c81650a2900ae014801f000614b4002947f00021ac400981b70baa11948ff84f90a29007e0048005000200a4358801f032e014c016401f800a000436086b10026164c00f9449012629d4075801c803f001400086bb00520242004c02b000e00a4009801f000a000427d80030012013416086c9007229dc03595b1036611ac043807713f901362ea800900522f04002800109f6000c53b95b11e4602fca9c818326a5002601580290026001400086bb000600e41c482ad2b620134a40804f0abe)) (q (ReplayFast.packedGroup 5 0x13f2006c003000e1d6463581f500160c7c2ee85e307e6006401380590d66002496d82c7001a003e32f825506fa003c0b8809b10d640fa007c0050cbe11840bb941504a1003600381f500160c7c0fc400b8006001c0178c6b03ea009c02c803500aa00dc1af805106f20082003c2570bc6000c01e86c5098a001c017802b030e197c04a805705da1052003c6b100361b1401e85e30cbe001c5778243240a002c04f89a08017197c90282ae800f17742f184c500321ac400d86c50d7600f400382570006001432f800b1226011c121805d08be00e4006801522d605ac8d78385024201d2005c6b10eb2001432f836c80131d64002865f08f6004c00580090d620db2005c0090eb211ec00985e30bba001426286012a2a003c005400983ea178c3ac847b000e177435986c507e60064a9084aa800f178c2ee80030eb24f1caf580170d3a098400c84d10bb657ac12b85dd25b601bc1b740038eb218f42ee85e300060fcc00c8009000e033c00180090d8a1acc2ee863d003a0a84209401d800a1b141ad84530b4a01b2004c0cf0c7a1d64002865f08be1044009847b0006007c90886c509e20a02001c00504ae178c2ee863d0cbe002401e84c500660064001845f030e1044021805f12260d6463b40038eb217742f1863d0012131400c8007000500263ac800506b6178c411804d082201aa001c759000a54540078c6b0bba178c31e84c5003200cc358865f007200f41ad82570a1e584c1ac800318ee093c20889128007121c10a8159072e014c0014007878a5452002c02f0cc2196c003801d0012016c00285dd0bd21acc02784130ad20a82002c00918b6007400281732c0a00bc02780230012016c00381d70cc2196c35e865f015611ec275923508524aa436e915500590016011800900b6198432d80070d7a0074055847b000a48d436e8429256213acaf183fe8047002402d86610cb6001c35e80ad0155002600380490bd24e0c004802f0cb6001c35e801d0bd2013c0ab87a508260c0c01284e50299002601180078bd200bc00e865f041a0554063800727062072003c029000e0294001831704322c2c2448008803b0074227801d008226ec01d92052ae6107c2c581db066e00fc1354041803a01242f4820d0c7a00749028001007e061a00ec01d0bd205ca00ec65f008a010428a82550cb6198412b824d005e17a499f856f01920ef419e82f10d520a2c0d3804b270a00740a7802880970114020865b04aa0ef42b786610bd24cfc06b833c808b01048c080712421010612b800100b6010405191811772484461485e9270a173c0c3804b0266017c36791948083197c000805b0d76) (q (ReplayFast.packedGroup 2 0x7d4000803b07e6001432f800900ba004c9b480308013000c00480070bba4b6c0fa8001063e00ec2f183f30032009c02c86b30eb20b1c00740018016001c12b8003000a197c0008049058203bc02e808308bd002e00380030cbe31ac0fa800b001a1454009c5dd0bc60fcc00c8759000a197c0b4941504e6) (ReplayFast.packedGroup 1 0x885e90cb6000c002865f000e002c0fa83f300020c7c0048353235d002600180070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33765 : (runProg 6 (evenMask 217) (s33765,get4 s33765 0) p33765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  intro h22 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,Z7356,(R u1 Z3 1)⟩,⟨Z984,(R Z4909 u76 76),Z984,Z984⟩,⟨Z1871,(R Z6086 u70 70),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z6906 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z166,(R (R Z4054 u76 76) u84 84),Z7632,Z166⟩,⟨Z1286,(R Z5059 u84 84),Z1286,Z1286⟩,⟨Z2033,Z6342,Z2033,Z2033⟩,⟨(R u42 Z2984 42),(R (R Z7018 u70 70) u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z491,(R Z4326 u96 96),Z7761,Z491⟩,⟨Z1393,(R (R Z5267 u84 84) u96 96),Z1393,Z1393⟩,⟨(R u48 Z2247 48),Z6684,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3212,Z7126,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),Z4592,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5722 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z6817,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z7233,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7422,(R u65 Z30 65)⟩,⟨(R u22 Z1081 22),(R (R Z4936 u76 76) u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1922,Z6140,Z1922,Z1922⟩,⟨Z2796,(R Z6930 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z238 65),(R Z4092 u76 76),Z7651,(R u65 Z238 65)⟩,⟨Z1302,(R Z5127 u96 96),Z1302,Z1302⟩,⟨Z2053,Z6456,Z2053,Z2053⟩,⟨(R u127 Z3056 127),Z7045,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4378 u96 96),(R Z7818 u104 104),(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5464,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2329,(R Z6726 u70 70),Z2329,Z2329⟩,⟨Z3229,(R Z7152 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5780,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6837,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7251,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,Z7451,(R u65 Z64 65)⟩,⟨(R Z1154 u24 24),(R Z4988 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1938,Z6192,Z1938,Z1938⟩,⟨(R u127 Z2846 127),(R Z6974 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4170,Z7681,(R u79 Z335 79)⟩,⟨Z1323,Z5157,Z1323,Z1323⟩,⟨(R u42 Z2143 42),Z6536,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7067,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u15 Z630 15),Z4460,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1495,Z5550,Z1495,Z1495⟩,⟨(R u48 Z2352 48),Z6746,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),Z7177,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4771 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z5982,Z1789,Z1789⟩,⟨(R u113 Z2574 113),Z6862,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3572,(R Z7274 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,Z7576,(R u65 Z127 65)⟩,⟨Z1235,(R Z5013 u76 76),Z1235,Z1235⟩,⟨(R (R Z1974 u70 70) u104 104),Z6250,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z6994 u70 70) u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4218 u84 84),Z7736,(R u65 Z434 65)⟩,⟨Z1339,(R Z5232 u84 84),Z1339,Z1339⟩,⟨(R Z2211 u47 47),Z6608,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3166 127),Z7107,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,(R Z4532 u96 96),Z691,Z691⟩,⟨(R u22 Z1514 22),Z5629,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6774,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩,⟨⟨Z917,(R Z4851 u96 96),Z917,Z917⟩,⟨Z1827,(R Z6050 u70 70),Z1827,Z1827⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z6888 u70 70),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3619,Z7302,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7361,(R u1 Z18 1)⟩,⟨Z1023,(R Z4918 u76 76),Z1023,Z1023⟩,⟨Z1894,(R Z6098 u70 70),Z1894,Z1894⟩,⟨(R u22 Z2762 22),(R (R Z6910 u70 70) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4066 u76 76),Z7637,(R (R Z188 u76 76) u84 84)⟩,⟨Z1290,(R Z5065 u84 84),Z1290,Z1290⟩,⟨Z2037,Z6412,Z2037,Z2037⟩,⟨Z2998,(R Z7027 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4334,Z7768,(R (R Z508 u76 76) u106 106)⟩,⟨Z1397,(R Z5274 u84 84),Z1397,Z1397⟩,⟨(R u48 (R u42 Z2255 42) 48),Z6700,(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨Z3217,(R Z7130 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4626,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5744 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6821,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7238,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7429,Z35⟩,⟨(R u22 Z1085 22),(R (R Z4968 u76 76) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1926,Z6150,Z1926,Z1926⟩,⟨(R Z2803 u86 86),(R Z6937 u70 70),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4112 u76 76),Z7659,(R u22 Z261 22)⟩,⟨Z1306,Z5135,Z1306,Z1306⟩,⟨Z2125,Z6474,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7049,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,Z4392,(R Z7825 u104 104),Z580⟩,⟨Z1471,Z5515,Z1471,Z1471⟩,⟨Z2339,Z6731,Z2339,Z2339⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7157 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z758,(R Z4737 u76 76),Z758,Z758⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨(R u49 Z2546 49),(R Z6841 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,Z7256,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7470 u104 104),(R u65 Z71 65)⟩,⟨(R u88 Z1161 88),(R Z4993 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1942,Z6204,Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R Z6980 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R Z7690 u104 104),(R u79 Z346 79)⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨(R u42 Z2147 42),Z6552,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3124,Z7072,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4478,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z5556,Z1500,Z1500⟩,⟨Z2358,Z6753,Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z7183,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4776 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,Z6008,Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R Z6867 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,Z7279,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3996,Z7592,Z139⟩,⟨Z1259,(R Z5020 u76 76),Z1259,Z1259⟩,⟨Z1978,Z6276,Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z6999 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4232 u84 84),Z7743,(R u65 Z446 65)⟩,⟨Z1366,(R Z5238 u84 84),Z1366,Z1366⟩,⟨Z2224,(R Z6632 u104 104),Z2224,Z2224⟩,⟨Z3195,(R Z7111 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z704,(R Z4544 u96 96),Z704,Z704⟩,⟨(R u22 Z1518 22),(R Z5655 u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6781,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,Z7215,Z3351,Z3351⟩⟩,⟨⟨Z939,Z4862,Z939,Z939⟩,⟨Z1836,(R Z6062 u70 70),Z1836,Z1836⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z6892 u70 70),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3637,Z7333,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7381 u104 104),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z4925 u76 76) u84 84),Z1063,Z1063⟩,⟨Z1900,Z6108,Z1900,Z1900⟩,⟨(R u22 Z2769 22),(R Z6915 u70 70),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4074 u76 76),Z7642,(R (R Z192 u76 76) u84 84)⟩,⟨Z1294,Z5103,Z1294,Z1294⟩,⟨(R u48 Z2041 48),Z6428,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,(R Z7033 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4348,Z7787,Z512⟩,⟨Z1405,(R Z5284 u84 84),Z1405,Z1405⟩,⟨Z2295,(R Z6715 u70 70),Z2295,Z2295⟩,⟨Z3221,Z7135,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z745 79),Z4638,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),Z5756,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2529 113),Z6825,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7242,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7434,(R u1 Z39 1)⟩,⟨(R u22 Z1095 22),(R Z4973 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1930,Z6166,Z1930,Z1930⟩,⟨(R u63 Z2814 63),(R Z6941 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z269,Z4130,Z7666,Z269⟩,⟨Z1315,(R Z5140 u96 96),Z1315,Z1315⟩,⟨(R Z2134 u106 106),Z6492,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7057,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z586,Z4422,(R Z7832 u104 104),Z586⟩,⟨Z1481,(R Z5533 u96 96),Z1481,Z1481⟩,⟨Z2343,Z6737,Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z7163,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4743 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1759 u106 106),Z5856,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2550 49),Z6846,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,Z7264,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7481,(R u1 Z91 1)⟩,⟨Z1181,(R (R Z5002 u76 76) u96 96),Z1181,Z1181⟩,⟨Z1948,Z6216,Z1948,Z1948⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6985 u70 70) u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4202 u84 84),(R Z7716 u104 104),(R Z378 u24 24)⟩,⟨Z1331,(R Z5213 u84 84),Z1331,Z1331⟩,⟨(R u42 Z2151 42),Z6568,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R Z5599 u96 96),Z1504,Z1504⟩,⟨(R u48 Z2362 48),Z6759,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3273 63),Z7189,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z864,Z4813,Z864,Z864⟩,⟨Z1815,Z6028,Z1815,Z1815⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6874,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3591,Z7285,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z158,Z4012,Z7604,Z158⟩,⟨Z1265,(R Z5026 u76 76),Z1265,Z1265⟩,⟨Z2015,Z6292,Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z7007 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4244 u84 84),(R Z7749 u104 104),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5247 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨Z3199,Z7116,Z3199,Z3199⟩⟩,⟨⟨Z713,Z4558,Z713,Z713⟩,⟨Z1533,Z5671,Z1533,Z1533⟩,⟨(R u48 Z2471 48),(R Z6786 u104 104),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3357,Z7225,Z3357,Z3357⟩⟩,⟨⟨Z961,Z4868,Z961,Z961⟩,⟨(R u116 Z1852 116),(R Z6070 u70 70),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2719 49),(R Z6896 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7339,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7390,(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R (R Z4929 u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨Z2787,(R Z6921 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z213 1),(R Z4082 u76 76),Z7646,(R u1 Z213 1)⟩,⟨Z1298,Z5112,Z1298,Z1298⟩,⟨(R u48 Z2047 48),Z6444,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7040,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R Z7801 u104 104),(R u79 Z550 79)⟩,⟨(R Z1416 u60 60),(R Z5298 u84 84),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R Z2319 u47 47),(R Z6721 u70 70),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3225,Z7144,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),Z4684,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5763,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),Z6830,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z7247,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7442,(R u1 Z43 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z4980 u76 76) u96 96),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1934,Z6174,Z1934,Z1934⟩,⟨(R u127 Z2834 127),(R (R Z6964 u70 70) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4154,(R Z7672 u104 104),(R u15 Z320 15)⟩,⟨Z1319,Z5149,Z1319,Z1319⟩,⟨(R u42 Z2139 42),Z6514,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u124 Z3110 124),Z7062,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z618,Z4432,Z7839,Z618⟩,⟨Z1491,Z5542,Z1491,Z1491⟩,⟨Z2348,(R Z6741 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z7172,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4760,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6852,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3553,Z7268,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7488,(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5007 u76 76) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1967,Z6232,Z1967,Z1967⟩,⟨(R u116 Z2886 116),(R Z6990 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4210 u84 84) u96 96),Z7726,(R (R Z401 u70 70) u104 104)⟩,⟨Z1335,(R Z5226 u84 84),Z1335,Z1335⟩,⟨(R u42 Z2155 42),Z6588,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3162 127),Z7101,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4520 u96 96),Z671,Z671⟩,⟨Z1510,Z5608,Z1510,Z1510⟩,⟨Z2382,Z6764,Z2382,Z2382⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7193,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4818,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1820,(R Z6036 u70 70),Z1820,Z1820⟩,⟨(R u113 Z2635 113),Z6883,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7292,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,Z4032,Z7622,Z162⟩,⟨Z1277,(R Z5044 u76 76),Z1277,Z1277⟩,⟨(R Z2028 u104 104),Z6312,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7012 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,Z4316,Z7754,Z471⟩,⟨Z1388,(R (R Z5259 u84 84) u96 96),Z1388,Z1388⟩,⟨Z2241,Z6672,Z2241,Z2241⟩,⟨Z3208,Z7120,Z3208,Z3208⟩⟩,⟨⟨(R Z721 u70 70),Z4572,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5711 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6792,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3375,Z7229,Z3375,Z3375⟩⟩,⟨⟨(R Z967 u84 84),Z4875,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,(R Z6078 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2733 113),(R Z6901 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,Z7348,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,Z7357,(R u1 Z5 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4910 u76 76) u96 96),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1873,(R Z6088 u70 70),Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R Z6907 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z167,(R (R Z4056 u76 76) u84 84),Z7633,Z167⟩,⟨Z1287,(R Z5061 u84 84),Z1287,Z1287⟩,⟨Z2034,Z6348,Z2034,Z2034⟩,⟨(R Z2987 u60 60),(R (R Z7020 u70 70) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z502,(R Z4328 u96 96),Z7762,Z502⟩,⟨Z1394,(R Z5268 u84 84),Z1394,Z1394⟩,⟨(R u48 Z2249 48),Z6686,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3213,Z7127,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),Z4604,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5724 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2517 49),Z6818,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3432,Z7234,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,Z7423,(R u65 Z31 65)⟩,⟨(R u22 Z1082 22),(R Z4956 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1923,(R Z6141 u104 104),Z1923,Z1923⟩,⟨Z2800,(R Z6934 u70 70),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R Z7653 u104 104),(R u65 Z239 65)⟩,⟨Z1303,Z5128,Z1303,Z1303⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7046 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4380 u96 96),(R Z7819 u104 104),(R Z562 u76 76)⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨Z2330,(R Z6727 u70 70),Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z7153 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5787,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6838,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3503,Z7252,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,Z7452,(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),(R Z4990 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1939,Z6194,Z1939,Z1939⟩,⟨(R u127 Z2847 127),(R (R Z6975 u70 70) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4178,Z7683,(R u79 Z340 79)⟩,⟨Z1324,Z5159,Z1324,Z1324⟩,⟨(R u42 Z2144 42),Z6540,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7069,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4470 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,Z5551,Z1496,Z1496⟩,⟨(R u42 Z2354 42),Z6747,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3260 127),Z7178,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4773 u84 84) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z5984,Z1791,Z1791⟩,⟨(R u113 Z2575 113),(R Z6863 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,(R Z7276 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u84 84),Z7577,(R u65 Z128 65)⟩,⟨Z1236,(R Z5015 u76 76),Z1236,Z1236⟩,⟨(R Z1975 u70 70),Z6254,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2912,(R Z6995 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4222 u84 84),Z7739,(R u65 Z437 65)⟩,⟨Z1340,(R Z5234 u84 84),Z1340,Z1340⟩,⟨(R Z2212 u47 47),Z6612,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3175,Z7108,Z3175,Z3175⟩⟩,⟨⟨Z694,(R Z4534 u96 96),Z694,Z694⟩,⟨(R u22 Z1515 22),Z5640,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6775,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3324,Z7198,Z3324,Z3324⟩⟩,⟨⟨Z922,(R Z4856 u96 96),Z922,Z922⟩,⟨Z1829,(R Z6054 u70 70),Z1829,Z1829⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6889 u70 70),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3620,Z7305,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7363 u104 104),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),(R Z4920 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1896,(R Z6100 u70 70),Z1896,Z1896⟩,⟨(R u22 Z2766 22),(R Z6911 u70 70),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4068 u76 76),Z7638,(R Z189 u76 76)⟩,⟨Z1291,(R Z5070 u84 84),Z1291,Z1291⟩,⟨(R u48 Z2038 48),Z6416,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z3002 124),(R Z7029 u70 70),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4338,(R Z7777 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1399,(R Z5277 u84 84),Z1399,Z1399⟩,⟨(R u48 Z2260 48),Z6712,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3218,Z7131,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5751 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6822 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7239,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,Z7430,(R u1 Z36 1)⟩,⟨(R u22 Z1086 22),(R Z4969 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1927,Z6152,Z1927,Z1927⟩,⟨(R Z2804 u86 86),(R Z6938 u70 70),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z262,(R Z4120 u76 76),(R Z7660 u104 104),Z262⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨(R Z2130 u106 106),Z6476,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7051,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z581,Z4410,(R Z7826 u104 104),Z581⟩,⟨Z1478,(R Z5521 u96 96),Z1478,Z1478⟩,⟨Z2340,Z6732,Z2340,Z2340⟩,⟨(R u127 Z3248 127),Z7158,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4740 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z1723 42),Z5827,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2547 49),Z6842,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3512,(R Z7258 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3868,(R Z7472 u104 104),(R Z87 u70 70)⟩,⟨(R u88 Z1162 88),(R Z4996 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1943,(R Z6208 u104 104),Z1943,Z1943⟩,⟨Z2855,(R Z6981 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z353,(R Z4196 u84 84),Z7692,Z353⟩,⟨Z1328,Z5167,Z1328,Z1328⟩,⟨(R u42 Z2148 42),Z6556,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3127 63),(R Z7075 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,Z5558,Z1501,Z1501⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6754,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7184,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4778 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,Z6012,Z1812,Z1812⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6868 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3586,Z7281,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z141,Z4000,Z7593,Z141⟩,⟨Z1260,(R Z5021 u76 76),Z1260,Z1260⟩,⟨Z1989,Z6280,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z7000 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4234 u84 84),Z7744,(R u65 Z447 65)⟩,⟨Z1369,(R Z5239 u84 84),Z1369,Z1369⟩,⟨Z2229,(R Z6636 u104 104),Z2229,Z2229⟩,⟨Z3196,Z7112,Z3196,Z3196⟩⟩,⟨⟨Z707,(R Z4550 u96 96),Z707,Z707⟩,⟨Z1519,(R Z5660 u96 96),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6782,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩,⟨⟨Z940,Z4863,Z940,Z940⟩,⟨Z1846,(R Z6064 u70 70),Z1846,Z1846⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6893 u70 70),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3639,(R Z7336 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R Z7382 u104 104),(R u65 Z23 65)⟩,⟨Z1064,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1064,Z1064⟩,⟨Z1905,Z6112,Z1905,Z1905⟩,⟨(R u22 Z2773 22),(R Z6916 u70 70),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4076 u76 76),Z7643,(R (R Z193 u76 76) u84 84)⟩,⟨Z1295,(R Z5104 u96 96),Z1295,Z1295⟩,⟨Z2042,Z6430,Z2042,Z2042⟩,⟨(R Z3016 u106 106),(R Z7036 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4350,Z7789,(R u15 Z518 15)⟩,⟨Z1406,(R Z5287 u84 84),Z1406,Z1406⟩,⟨Z2300,(R Z6716 u70 70),Z2300,Z2300⟩,⟨Z3222,Z7136,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4640,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),Z5758,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),Z6827,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z7243,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7437 u104 104),(R u1 Z40 1)⟩,⟨(R u22 Z1096 22),(R Z4974 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R Z6942 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z4142,(R Z7668 u104 104),Z300⟩,⟨Z1316,(R Z5145 u96 96),Z1316,Z1316⟩,⟨Z2135,Z6496,Z2135,Z2135⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7058,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z587,(R Z4426 u96 96),Z7833,Z587⟩,⟨Z1482,(R Z5536 u96 96),Z1482,Z1482⟩,⟨Z2344,Z6738,Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z7165,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4748 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1761,Z5867,Z1761,Z1761⟩,⟨(R u49 Z2551 49),Z6847,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3539,(R Z7265 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,Z7482,(R u1 Z92 1)⟩,⟨(R u88 Z1218 88),(R (R Z5003 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1955,Z6220,Z1955,Z1955⟩,⟨(R Z2883 u24 24),(R Z6986 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4204 u84 84),(R Z7717 u104 104),(R Z379 u24 24)⟩,⟨Z1332,(R Z5222 u84 84),Z1332,Z1332⟩,⟨(R u42 Z2152 42),(R Z6576 u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3152 127),Z7095,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4514 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1505 22),(R Z5600 u96 96),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u48 Z2363 48),Z6760,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7190,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u22 Z875 22),(R Z4815 u96 96),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1817,(R Z6030 u70 70),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6876,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7286,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z4014,Z7611,Z159⟩,⟨Z1268,(R Z5028 u76 76),Z1268,Z1268⟩,⟨(R Z2024 u104 104),Z6300,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7009 u70 70) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,(R Z4250 u84 84),(R Z7750 u104 104),Z459⟩,⟨Z1376,(R Z5250 u84 84),Z1376,Z1376⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,⟨Z3200,Z7117,Z3200,Z3200⟩⟩,⟨⟨Z716,Z4560,Z716,Z716⟩,⟨Z1536,Z5679,Z1536,Z1536⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6788,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3359,Z7226,Z3359,Z3359⟩⟩,⟨⟨(R Z964 u84 84),Z4870,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R Z6072 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2727 113),(R Z6897 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7341,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,Z7391,(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),(R (R Z4931 u76 76) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1918,Z6128,Z1918,Z1918⟩,⟨Z2790,(R Z6923 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u76 76),Z7647,(R u65 Z232 65)⟩,⟨Z1299,Z5114,Z1299,Z1299⟩,⟨(R u48 Z2048 48),Z6446,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7041,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4366,Z7808,(R u79 Z551 79)⟩,⟨(R Z1418 u60 60),(R Z5302 u84 84),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2326,(R Z6722 u70 70),Z2326,Z2326⟩,⟨Z3226,(R Z7145 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4698,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5765,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6832 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7248,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7443,(R u1 Z44 1)⟩,⟨Z1129,(R Z4981 u76 76),Z1129,Z1129⟩,⟨Z1935,Z6184,Z1935,Z1935⟩,⟨(R u127 Z2837 127),(R Z6970 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4156,Z7674,(R u79 Z328 79)⟩,⟨Z1320,Z5152,Z1320,Z1320⟩,⟨(R u42 Z2140 42),Z6516,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7063,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4438,Z7842,(R u15 Z619 15)⟩,⟨Z1492,Z5543,Z1492,Z1492⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6742,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u127 Z3256 127),Z7173,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4763,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6854,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3559,Z7270,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7567,(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5009 u76 76) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z1971 u104 104),Z6234,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6991 u70 70),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4212 u84 84) u96 96),Z7732,(R u1 Z414 1)⟩,⟨Z1336,(R Z5227 u84 84),Z1336,Z1336⟩,⟨(R u42 Z2156 42),Z6596,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3163 127),Z7102,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,(R Z4522 u96 96),Z688,Z688⟩,⟨(R u22 Z1511 22),Z5609,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2383,Z6768,Z2383,Z2383⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4823,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1822,(R Z6038 u70 70),Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R Z6884 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7295,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,Z4040,Z7623,Z163⟩,⟨Z1282,(R Z5046 u76 76),Z1282,Z1282⟩,⟨Z2029,Z6328,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z7014 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u42 Z472 42),Z4318,Z7755,(R u42 Z472 42)⟩,⟨Z1389,(R (R Z5260 u84 84) u96 96),Z1389,Z1389⟩,⟨Z2242,Z6674,Z2242,Z2242⟩,⟨Z3209,(R Z7121 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z722 u70 70),Z4578,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1549 u96 96),(R Z5714 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6811 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3392,Z7230,Z3392,Z3392⟩⟩,⟨⟨Z972,Z4880,Z972,Z972⟩,⟨(R u116 Z1860 116),(R Z6080 u70 70),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2738 113),(R Z6902 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,Z7351,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,Z7358,(R u1 Z6 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4911 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1874,(R Z6094 u70 70),Z1874,Z1874⟩,⟨Z2750,(R Z6908 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z174,(R Z4062 u76 76),Z7634,Z174⟩,⟨Z1288,(R (R Z5062 u84 84) u96 96),Z1288,Z1288⟩,⟨(R u48 Z2035 48),Z6404,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 Z2992 124),(R (R Z7021 u70 70) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4330,Z7764,(R Z506 u76 76)⟩,⟨Z1395,(R Z5269 u84 84),Z1395,Z1395⟩,⟨Z2251,Z6688,Z2251,Z2251⟩,⟨Z3214,Z7128,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),Z4610,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5727 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6819,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,Z7236,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7424,(R u65 Z32 65)⟩,⟨(R u22 Z1083 22),(R Z4957 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1924,(R Z6144 u104 104),Z1924,Z1924⟩,⟨(R Z2801 u86 86),(R Z6935 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4100 u76 76),Z7655,(R Z244 u70 70)⟩,⟨Z1304,Z5129,Z1304,Z1304⟩,⟨(R u42 Z2084 42),(R Z6466 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3061 127),Z7047,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z573,Z4384,(R Z7822 u104 104),Z573⟩,⟨Z1452,(R Z5510 u96 96),Z1452,Z1452⟩,⟨Z2331,(R Z6729 u70 70),Z2331,Z2331⟩,⟨(R u63 Z3234 63),(R Z7154 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4733 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5793,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),Z6839,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3505,Z7253,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7454 u104 104),(R u65 Z69 65)⟩,⟨(R u88 Z1158 88),(R (R Z4991 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1940,Z6196,Z1940,Z1940⟩,⟨(R u127 Z2849 127),(R Z6977 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4180,Z7684,(R u79 Z343 79)⟩,⟨Z1325,Z5160,Z1325,Z1325⟩,⟨(R u42 Z2145 42),(R Z6544 u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7070,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4472 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,Z5553,Z1497,Z1497⟩,⟨(R u42 Z2355 42),Z6749,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3261 127),Z7179,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4774 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,Z5992,Z1796,Z1796⟩,⟨(R u113 Z2576 113),(R Z6864 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3577,(R Z7277 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3984 u84 84),Z7587,(R u65 Z129 65)⟩,⟨Z1256,(R Z5016 u76 76),Z1256,Z1256⟩,⟨(R (R Z1976 u70 70) u104 104),Z6256,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6996 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4224 u84 84),Z7740,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5236 u84 84) u96 96),Z1341,Z1341⟩,⟨Z2217,Z6616,Z2217,Z2217⟩,⟨Z3177,Z7109,Z3177,Z3177⟩⟩,⟨⟨Z695,(R Z4536 u96 96),Z695,Z695⟩,⟨Z1516,(R Z5653 u96 96),Z1516,Z1516⟩,⟨(R (R Z2397 u106 106) u112 112),Z6777,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4859,Z926,Z926⟩,⟨Z1831,(R Z6056 u70 70),Z1831,Z1831⟩,⟨(R u116 Z2685 116),(R Z6890 u70 70),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3632,Z7331,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7377 u104 104),(R u65 Z20 65)⟩,⟨(R u22 Z1027 22),(R (R Z4923 u76 76) u84 84),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨Z2767,(R Z6912 u70 70),Z2767,Z2767⟩⟩,⟨⟨(R Z190 u84 84),(R Z4070 u76 76),Z7639,(R Z190 u84 84)⟩,⟨Z1292,(R Z5072 u84 84),Z1292,Z1292⟩,⟨(R u48 Z2039 48),Z6420,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 Z3004 124),(R Z7030 u70 70),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4340,(R Z7780 u104 104),(R Z510 u106 106)⟩,⟨Z1400,(R Z5280 u84 84),Z1400,Z1400⟩,⟨(R u124 Z2276 124),(R Z6713 u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3219,Z7132,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),Z4630,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5753,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6823,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7240,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,Z7432,(R u1 Z37 1)⟩,⟨(R u22 Z1093 22),(R Z4970 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1928,Z6156,Z1928,Z1928⟩,⟨(R Z2805 u86 86),(R (R Z6939 u70 70) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4122 u84 84),Z7662,(R u22 Z263 22)⟩,⟨Z1308,(R Z5138 u96 96),Z1308,Z1308⟩,⟨(R Z2131 u106 106),Z6480,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3100 124),Z7052,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z582,Z4412,(R Z7828 u104 104),Z582⟩,⟨Z1479,Z5531,Z1479,Z1479⟩,⟨Z2341,Z6733,Z2341,Z2341⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4741 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1735,Z5831,Z1735,Z1735⟩,⟨(R u49 Z2548 49),Z6843,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3528,Z7260,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7473 u104 104),Z88⟩,⟨Z1168,(R Z4999 u76 76),Z1168,Z1168⟩,⟨Z1944,Z6212,Z1944,Z1944⟩,⟨Z2859,(R Z6982 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z366,(R Z4198 u84 84),Z7696,Z366⟩,⟨Z1329,Z5169,Z1329,Z1329⟩,⟨(R u42 Z2149 42),Z6562,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3128 63),Z7077,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4490,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1502 22),Z5563,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6755,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R u63 Z3268 63),Z7186,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,Z6016,Z1813,Z1813⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6870,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3587,Z7282,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z149,(R Z4008 u96 96),Z7596,Z149⟩,⟨Z1262,(R Z5023 u76 76),Z1262,Z1262⟩,⟨(R Z2001 u47 47),Z6286,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2943 113),(R (R Z7002 u70 70) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4236 u84 84),Z7746,(R u65 Z449 65)⟩,⟨Z1370,(R Z5244 u84 84),Z1370,Z1370⟩,⟨Z2230,(R Z6646 u104 104),Z2230,Z2230⟩,⟨Z3197,Z7113,Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4552 u96 96),Z709,Z709⟩,⟨(R u22 Z1520 22),(R Z5662 u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6783,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,(R Z7220 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z941,Z4865,Z941,Z941⟩,⟨(R u116 Z1847 116),(R Z6066 u70 70),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2700,(R (R Z6894 u70 70) u104 104),Z2700,Z2700⟩,⟨Z3641,Z7337,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7387,(R u65 Z24 65)⟩,⟨Z1065,(R (R Z4927 u76 76) u84 84),Z1065,Z1065⟩,⟨Z1906,Z6120,Z1906,Z1906⟩,⟨Z2781,(R Z6917 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4078 u76 76) u96 96),Z7644,(R u1 Z200 1)⟩,⟨Z1296,Z5105,Z1296,Z1296⟩,⟨(R u48 Z2044 48),Z6432,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,Z7037,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4352,(R Z7798 u104 104),(R u15 Z519 15)⟩,⟨Z1408,(R Z5289 u84 84),Z1408,Z1408⟩,⟨(R Z2317 u47 47),(R Z6719 u70 70),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3223,(R Z7138 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),Z4646,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5760,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,Z7244,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,Z7439,(R u1 Z41 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4976 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1932,Z6170,Z1932,Z1932⟩,⟨(R u63 Z2820 63),(R Z6944 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4146 u96 96),(R Z7669 u104 104),(R u15 Z308 15)⟩,⟨Z1317,(R Z5147 u96 96),Z1317,Z1317⟩,⟨(R u42 Z2137 42),Z6500,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7060,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z588,(R Z4428 u96 96),Z7835,Z588⟩,⟨Z1483,(R Z5539 u96 96),Z1483,Z1483⟩,⟨Z2345,Z6739,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7166,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4750 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1762 u106 106),(R Z5954 u70 70),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6849 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3540,Z7266,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7484,(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5004 u76 76) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1956,Z6226,Z1956,Z1956⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6987 u70 70),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4206 u84 84),Z7722,(R u88 Z385 88)⟩,⟨Z1333,(R (R Z5224 u84 84) u96 96),Z1333,Z1333⟩,⟨(R u42 Z2153 42),Z6580,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3153 127),Z7096,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4516 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1508 22),(R Z5605 u96 96),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 Z2364 48),Z6762,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7191,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z888,Z4816,Z888,Z888⟩,⟨Z1818,(R Z6032 u70 70),Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z6877,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7288,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z4018,(R Z7613 u104 104),Z160⟩,⟨Z1273,(R Z5030 u76 76),Z1273,Z1273⟩,⟨(R Z2025 u104 104),Z6306,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7010 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4252 u84 84),(R Z7752 u104 104),(R u42 Z463 42)⟩,⟨Z1381,(R Z5257 u84 84),Z1381,Z1381⟩,⟨Z2238,Z6660,Z2238,Z2238⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩,⟨⟨(R Z718 u70 70),Z4566,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1545,(R Z5708 u96 96),Z1545,Z1545⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6789,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩,⟨⟨(R Z965 u84 84),Z4871,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u116 Z1854 116),(R (R Z6073 u70 70) u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2731 113),(R Z6899 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,Z7342,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7394,(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R (R Z4932 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1919,Z6132,Z1919,Z1919⟩,⟨Z2791,(R (R Z6925 u70 70) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z233 65),(R Z4086 u76 76),Z7648,(R u65 Z233 65)⟩,⟨Z1300,Z5115,Z1300,Z1300⟩,⟨Z2049,Z6448,Z2049,Z2049⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7042,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4368,Z7810,(R u79 Z555 79)⟩,⟨(R Z1420 u60 60),(R Z5311 u84 84),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2327,(R Z6723 u70 70),Z2327,Z2327⟩,⟨Z3227,Z7150,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5767,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6834,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7249,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7446 u104 104),(R u1 Z45 1)⟩,⟨(R Z1151 u24 24),(R Z4982 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1936,Z6186,Z1936,Z1936⟩,⟨(R u127 Z2840 127),(R Z6971 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4158,Z7677,(R u79 Z331 79)⟩,⟨Z1321,Z5154,Z1321,Z1321⟩,⟨(R u42 Z2141 42),Z6520,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7064,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4440,Z7845,(R u15 Z621 15)⟩,⟨Z1493,Z5545,Z1493,Z1493⟩,⟨(R u48 Z2350 48),Z6743,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3257 127),Z7175,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4765,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1787,Z5964,Z1787,Z1787⟩,⟨(R u113 Z2572 113),Z6855,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3560,(R Z7272 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u76 76),(R Z7571 u104 104),(R u65 Z118 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5011 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6242,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u116 Z2896 116),(R Z6992 u70 70),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4214 u84 84),(R Z7734 u104 104),(R u1 Z415 1)⟩,⟨Z1337,(R Z5229 u84 84),Z1337,Z1337⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7105,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,(R Z4524 u96 96),Z689,Z689⟩,⟨Z1512,Z5611,Z1512,Z1512⟩,⟨Z2384,Z6769,Z2384,Z2384⟩,⟨Z3318,(R Z7195 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z914 u84 84),(R Z4849 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1823,(R Z6040 u70 70),Z1823,Z1823⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6885 u70 70),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3617,Z7296,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z164,Z4048,Z7626,Z164⟩,⟨Z1283,(R Z5048 u76 76),Z1283,Z1283⟩,⟨Z2031,Z6330,Z2031,Z2031⟩,⟨Z2961,(R (R Z7016 u70 70) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u42 Z475 42),Z4320,Z7758,(R u42 Z475 42)⟩,⟨Z1390,(R (R Z5262 u84 84) u96 96),Z1390,Z1390⟩,⟨(R u48 (R u42 Z2243 42) 48),Z6676,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨Z3210,Z7122,Z3210,Z3210⟩⟩,⟨⟨(R Z723 u70 70),Z4580,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5716 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2509 49),Z6813,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7231 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z973,Z4882,Z973,Z973⟩,⟨(R u116 Z1864 116),(R Z6082 u70 70),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2739 113),(R Z6904 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,Z7352,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7360,(R u1 Z8 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4912 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1893,(R Z6096 u70 70),Z1893,Z1893⟩,⟨Z2753,(R Z6909 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z180,(R Z4064 u76 76),(R Z7636 u104 104),Z180⟩,⟨Z1289,(R Z5064 u84 84),Z1289,Z1289⟩,⟨Z2036,Z6408,Z2036,Z2036⟩,⟨(R u124 Z2995 124),(R Z7026 u70 70),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4332,Z7765,(R (R Z507 u76 76) u106 106)⟩,⟨Z1396,(R Z5271 u84 84),Z1396,Z1396⟩,⟨(R u48 (R u42 Z2253 42) 48),Z6696,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨Z3216,Z7129,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z738 15),Z4612,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5729 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6820,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,Z7237,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7427 u104 104),(R u65 Z34 65)⟩,⟨(R u22 Z1084 22),(R Z4966 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1925,Z6148,Z1925,Z1925⟩,⟨(R Z2802 u86 86),(R Z6936 u70 70),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4110 u76 76),Z7658,(R u22 Z255 22)⟩,⟨Z1305,Z5130,Z1305,Z1305⟩,⟨Z2121,Z6472,Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7048,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4390,(R Z7823 u104 104),Z579⟩,⟨Z1470,Z5511,Z1470,Z1470⟩,⟨Z2338,(R Z6730 u70 70),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R Z7156 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4734 u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5808,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6840,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z7255,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7459,(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R Z4992 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1941,Z6200,Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R Z6978 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,Z7687,(R u79 Z344 79)⟩,⟨Z1326,Z5162,Z1326,Z1326⟩,⟨(R u42 Z2146 42),Z6548,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u124 Z3120 124),Z7071,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4476,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z5554,Z1499,Z1499⟩,⟨Z2356,Z6752,Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z7181 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4775 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1800,(R Z6004 u104 104),Z1800,Z1800⟩,⟨(R u113 Z2577 113),(R Z6865 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3581,Z7278,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R Z7590 u104 104),(R u65 Z130 65)⟩,⟨Z1257,(R Z5018 u76 76),Z1257,Z1257⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6997 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4230 u84 84),(R Z7741 u104 104),(R u65 Z441 65)⟩,⟨Z1343,(R Z5237 u84 84),Z1343,Z1343⟩,⟨Z2218,Z6628,Z2218,Z2218⟩,⟨Z3194,Z7110,Z3194,Z3194⟩⟩,⟨⟨Z703,(R Z4542 u96 96),Z703,Z703⟩,⟨(R u22 Z1517 22),(R Z5654 u96 96),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6778,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3328,Z7201,Z3328,Z3328⟩⟩,⟨⟨Z938,Z4860,Z938,Z938⟩,⟨Z1833,(R Z6058 u70 70),Z1833,Z1833⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z6891 u70 70),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3633,Z7332,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7378 u104 104),(R u65 Z21 65)⟩,⟨Z1037,(R (R Z4924 u76 76) u84 84),Z1037,Z1037⟩,⟨Z1899,Z6106,Z1899,Z1899⟩,⟨(R u22 Z2768 22),(R Z6913 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4072 u76 76),Z7641,(R (R Z191 u76 76) u84 84)⟩,⟨Z1293,Z5090,Z1293,Z1293⟩,⟨Z2040,(R Z6424 u104 104),Z2040,Z2040⟩,⟨(R u124 Z3006 124),(R Z7032 u70 70),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4346,(R Z7781 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1402,(R Z5282 u84 84),Z1402,Z1402⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6714 u70 70),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3220,Z7133,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),Z4632,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5755,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6824,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7241 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,Z7433,(R u1 Z38 1)⟩,⟨(R u22 Z1094 22),(R Z4971 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1929,Z6164,Z1929,Z1929⟩,⟨Z2806,(R Z6940 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u22 Z267 22),(R Z4124 u84 84),Z7665,(R u22 Z267 22)⟩,⟨Z1314,(R Z5139 u96 96),Z1314,Z1314⟩,⟨(R Z2133 u106 106),Z6488,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3101 124),Z7056,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z585,Z4420,(R Z7829 u104 104),Z585⟩,⟨Z1480,(R Z5532 u96 96),Z1480,Z1480⟩,⟨Z2342,Z6736,Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z7162,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4742 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1751,Z5836,Z1751,Z1751⟩,⟨(R u49 Z2549 49),Z6844,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7263,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,Z7479,(R u1 Z89 1)⟩,⟨Z1171,(R Z5001 u76 76),Z1171,Z1171⟩,⟨Z1946,Z6214,Z1946,Z1946⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6984 u70 70),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4200 u84 84),Z7700,(R Z377 u24 24)⟩,⟨Z1330,Z5186,Z1330,Z1330⟩,⟨(R u42 Z2150 42),Z6564,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3140 63),Z7080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5598 u96 96),Z1503,Z1503⟩,⟨(R u48 (R u42 Z2361 42) 48),(R Z6757 u104 104),(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7187,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4783 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,Z6024,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6873,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3589,Z7283,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z150,Z4010,(R Z7598 u104 104),Z150⟩,⟨Z1264,(R Z5024 u76 76),Z1264,Z1264⟩,⟨(R Z2002 u47 47),Z6290,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2946 113),(R Z7004 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4242 u84 84),(R Z7748 u104 104),(R u65 Z450 65)⟩,⟨Z1371,(R Z5246 u84 84),Z1371,Z1371⟩,⟨Z2235,(R Z6652 u104 104),Z2235,Z2235⟩,⟨Z3198,Z7114,Z3198,Z3198⟩⟩,⟨⟨Z710,Z4556,Z710,Z710⟩,⟨Z1532,Z5663,Z1532,Z1532⟩,⟨(R u48 Z2465 48),Z6785,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3355,Z7222,Z3355,Z3355⟩⟩,⟨⟨Z960,Z4867,Z960,Z960⟩,⟨Z1848,(R Z6068 u70 70),Z1848,Z1848⟩,⟨(R u49 Z2706 49),(R Z6895 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,Z7338,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7388,(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R Z4928 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1907,Z6124,Z1907,Z1907⟩,⟨Z2782,(R Z6920 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4080 u76 76) u96 96),(R Z7645 u104 104),(R u1 Z201 1)⟩,⟨Z1297,Z5106,Z1297,Z1297⟩,⟨(R u48 Z2045 48),Z6436,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u63 Z3037 63),Z7038,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4358,(R Z7799 u104 104),(R u15 Z531 15)⟩,⟨Z1411,(R Z5291 u84 84),Z1411,Z1411⟩,⟨(R Z2318 u47 47),(R Z6720 u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3224,Z7141,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),Z4648,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5762,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),Z6829,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z7246,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7440,(R u1 Z42 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4978 u76 76),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1933,Z6172,Z1933,Z1933⟩,⟨(R u63 Z2826 63),(R Z6945 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4148 u96 96),(R Z7671 u104 104),(R u15 Z309 15)⟩,⟨Z1318,Z5148,Z1318,Z1318⟩,⟨(R u42 Z2138 42),Z6512,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u124 Z3109 124),(R Z7061 u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z590,Z4430,Z7836,Z590⟩,⟨Z1490,(R Z5541 u96 96),Z1490,Z1490⟩,⟨Z2347,Z6740,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7169,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4759,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u106 106),(R Z5956 u70 70),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6851,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3542,Z7267,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,Z7485,(R u65 Z115 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5006 u76 76) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1958,Z6228,Z1958,Z1958⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6988 u70 70),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4208 u84 84),Z7725,(R u88 Z396 88)⟩,⟨Z1334,(R Z5225 u84 84),Z1334,Z1334⟩,⟨(R u42 Z2154 42),Z6584,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3154 127),(R Z7100 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4518 u96 96),Z669,Z669⟩,⟨(R u22 Z1509 22),(R Z5607 u96 96),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u42 Z2367 42),Z6763,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3292 127),Z7192,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4817,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1819,(R Z6034 u70 70),Z1819,Z1819⟩,⟨(R u113 Z2634 113),Z6880,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7289,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z4020,(R Z7617 u104 104),Z161⟩,⟨Z1274,(R Z5033 u76 76),Z1274,Z1274⟩,⟨(R Z2027 u104 104),Z6310,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7011 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u42 Z466 42),Z4314,(R Z7753 u104 104),(R u42 Z466 42)⟩,⟨Z1387,(R (R Z5258 u84 84) u96 96),Z1387,Z1387⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨Z3203,Z7119,Z3203,Z3203⟩⟩,⟨⟨(R Z719 u70 70),Z4568,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5709 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6791,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3373,Z7228,Z3373,Z3373⟩⟩,⟨⟨(R Z966 u84 84),Z4873,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1858 116),(R (R Z6076 u70 70) u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2732 113),(R Z6900 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,Z7343,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,Z7397,(R u65 Z29 65)⟩,⟨Z1075,(R (R Z4934 u76 76) u84 84),Z1075,Z1075⟩,⟨Z1920,Z6136,Z1920,Z1920⟩,⟨Z2793,(R Z6927 u70 70),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z237 65),(R Z4090 u76 76),Z7650,(R u65 Z237 65)⟩,⟨Z1301,Z5118,Z1301,Z1301⟩,⟨(R u48 Z2050 48),Z6452,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7043,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4370,Z7813,(R u79 Z556 79)⟩,⟨(R u124 Z1424 124),Z5418,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2328,(R (R Z6724 u70 70) u104 104),Z2328,Z2328⟩,⟨Z3228,Z7151,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5776,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6835,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7250 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,Z7448,(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R Z4985 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1937,Z6188,Z1937,Z1937⟩,⟨(R u127 Z2841 127),(R Z6972 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4160,Z7680,(R u79 Z334 79)⟩,⟨Z1322,Z5156,Z1322,Z1322⟩,⟨(R u42 Z2142 42),Z6532,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u124 Z3113 124),Z7066,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4446,Z7848,(R u15 Z622 15)⟩,⟨Z1494,Z5548,Z1494,Z1494⟩,⟨(R u48 Z2351 48),Z6744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),Z7176,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4770 u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨(R u113 Z2573 113),Z6859,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3566,(R Z7273 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,Z7573,(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5012 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z1973 u70 70) u104 104),Z6246,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6993 u70 70),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4216 u84 84),Z7735,(R u1 Z426 1)⟩,⟨Z1338,(R Z5230 u84 84),Z1338,Z1338⟩,⟨Z2191,(R Z6604 u104 104),Z2191,Z2191⟩,⟨(R u127 Z3165 127),Z7106,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,(R Z4530 u96 96),Z690,Z690⟩,⟨Z1513,Z5614,Z1513,Z1513⟩,⟨Z2394,(R Z6772 u104 104),Z2394,Z2394⟩,⟨Z3320,Z7196,Z3320,Z3320⟩⟩,⟨⟨(R Z915 u86 86),(R Z4850 u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1825,(R Z6042 u70 70),Z1825,Z1825⟩,⟨(R u116 Z2679 116),(R Z6886 u70 70),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3618,Z7298,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z165,(R Z4052 u76 76),Z7629,Z165⟩,⟨Z1285,(R Z5050 u76 76),Z1285,Z1285⟩,⟨(R u48 Z2032 48),Z6336,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,(R (R Z7017 u70 70) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u42 Z478 42),Z4322,Z7759,(R u42 Z478 42)⟩,⟨Z1392,(R (R Z5265 u84 84) u96 96),Z1392,Z1392⟩,⟨(R u42 Z2246 42),Z6682,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3211,Z7123,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z726 15),Z4590,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1551 u86 86),(R Z5717 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2514 49),Z6814,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7232,Z3397,Z3397⟩⟩,⟨⟨Z978,(R (R Z4904 u76 76) u84 84),Z978,Z978⟩,⟨(R Z1866 u104 104),(R Z6084 u70 70),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2743 113),(R Z6905 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,(R Z7355 u104 104),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33765 ok33765)
