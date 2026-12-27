import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s35309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 8117396152626348228658) (lf 57349)) (node (lf 1035927981128999046) (lf 102265856147496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1712209) (lf 1004406080123928584) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279627) (lf 3408249) (lf 7674755370644922777670) (lf 10537279627)) (node (lf 26941189365801) (lf 8264961095818015064110) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206611) (lf 909818390569893926) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 8560280116893024223240) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237074) (lf 954842291477315600) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279119897) (lf 138546787516468) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321693) (lf 134155384815664) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975708) (lf 945837292856688660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12684861589) (lf 917528) (lf 12684861589) (lf 12684861589)) (node (lf 12027664488512367419398) (lf 1008922871206674504) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 860261) (lf 108864469827654) (lf 860261) (lf 860261)) (node (lf 3277077) (lf 7748542331546732412970) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3293523) (lf 9002947954557074407474) (lf 172037)) (node (lf 101716168335497) (lf 6862972516317008347180) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 74774039224328) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 7674611221371986198536) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 3473791) (lf 936859780415881290) (lf 9731956871)) (node (lf 92484965266054652776169490) (lf 954858784151896110) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430036119) (lf 105014769352746) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 801722100888240148) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 981863889644355600) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 116560715481146) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520916) (lf 122607492759602) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 936839987327270950) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 92369446043676) (lf 1319055) (lf 1319055)) (node (lf 44535120453641) (lf 7896161339924160348238) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 111057922941002) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 990889780730806320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8117477220718175928376) (lf 13356032135)) (node (lf 129205167038635) (lf 119858310889516) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470404365078758055954) (lf 1004403881905946644) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 68727597867061) (lf 8560090965708674318344) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389090458612408328) (lf 13826023502) (lf 9003056058540317540434) (lf 10035389090458612408328)) (node (lf 64325524299827) (lf 1135009369000722484) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978123) (lf 105014769844266) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 6936804515414115024916) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 783712100156669976) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 917576) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695248) (lf 1044940129259290680) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105473) (lf 909818391442309158) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 113260167282716) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 9298167936022699835476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751456828358694338600) (lf 1044950569250971730) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 945859281344233520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92368641532038) (lf 3260781) (lf 8560181066288524214332) (lf 92368641532038)) (node (lf 1417387) (lf 8265123224305089069100) (lf 1417387) (lf 1417387)) (node (lf 8929206034056095482002) (lf 81371108990996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 9002857859474782650376) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 138546787188788) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 114362027737136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 9002857866071852417044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477269) (lf 11543085080) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 136353804124246) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1044940129527726140) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 7453286339975785627690) (lf 3285391) (lf 3285391))) (node (node (lf 1867948) (lf 954848890426392604) (lf 1867948) (lf 1867948)) (node (lf 100949364644900102929465358) (lf 666607518017028104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 127558314983528) (lf 16846250155) (lf 16846250155)) (node (lf 3178809) (lf 990906273405468720) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 8560136024794692288562) (lf 155655)) (node (lf 26940786663433) (lf 117659019165736) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465169) (lf 909801897895477256) (lf 5436465169) (lf 5436465169)) (node (lf 1076488969238724782) (lf 6936723444023752441864) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 94568470151306) (lf 3506553) (lf 8560226107782356140102) (lf 94568470151306)) (node (lf 62125695688745) (lf 8264979110216524578862) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 945847187588923430) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 9003056017858387312648) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 100065222246416) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 116560447045686) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 1004406082942500914) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054572732) (lf 9003001981259928535060) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117414157133615939732) (lf 119852807815192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 981902372551442504) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 1099000917913403462) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 9002920928561263624234) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 9003056040948131495986) (lf 2617319431)) (node (lf 15637881001) (lf 9297942734051098345516) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192721) (lf 1099000913752653832) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 1597464) (lf 990902975944425546) (lf 13892706443)) (node (lf 133603213631667) (lf 9298140893534214635566) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255893) (lf 860290894329774122) (lf 15101255893) (lf 15101255893)) (node (lf 141303956283577) (lf 909808493555744788) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 8265069165716397735952) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 12483166266) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 1004406083345154104) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 91266713255974) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 7822194192156302082076) (lf 1269903) (lf 1269903)) (node (lf 7047028745) (lf 963883577471844430) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 945870277333106768) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 846777889042399280) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 8117504242315940200504) (lf 22541666230281)) (node (lf 1053944579064430763) (lf 138550008840236) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410953392339) (lf 909808494965243924) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582258228) (lf 7305739390291907379208) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10805715081) (lf 15033983072) (lf 1099005860212736104) (lf 10805715081)) (node (lf 64325255864341) (lf 14362001460) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 1099000916034355242) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 7748461254658811691028) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 927827290380009496) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 119860592590926) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450596896) (lf 1098983324787834936) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 8560280133385698639910) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 123155772080156) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 1008923971792142422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425576) (lf 1098993765584724050) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 1098981670956531760) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2885804043) (lf 3408241) (lf 8560199080687033729084) (lf 2885804043)) (node (lf 26941189349415) (lf 1135001672419770412) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 860280998456541222) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 891787500258377736) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161207443) (lf 756683909751963664) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1008919572671742004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 115455096930352) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 891794097328144404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 4832264216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 138553095848026) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1098983325056270396) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6936804527508742930474) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 1008892085954936860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 1004393985495842824) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 134148204101727) (lf 8389533805) (lf 8389533805)) (node (lf 3440955) (lf 990907372917112880) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 9002902918560800620594) (lf 1204359)) (node (lf 31339370061833) (lf 136350717116456) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192783) (lf 945830694914506760) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186161) (lf 8560036922513145774088) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11544002704) (lf 3375485) (lf 8560280150977884684358) (lf 11544002704)) (node (lf 62125695672337) (lf 113261375242286) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 1044940128051331110) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 7674593213570546450452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558702747794) (lf 113259361976336) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 136351656640566) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 936853737799548978) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 765703199339659302) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 113257214492696) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 1135024762163740744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449944167) (lf 1004418179181199434) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 9002956957358282653738) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 7674692312553558081592) (lf 9597689991)) (node (lf 1400875) (lf 94565516607532) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 860280997248581652) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 936823494652854280) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 13087653934) (lf 945870278205522000) (lf 7600842263877932630150)) (node (lf 133053390700723) (lf 12214255668) (lf 133053390700723) (lf 133053390700723)) (node (lf 136354475983060) (lf 909832139498405930) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018089) (lf 1044916484390125588) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330320810210796666888) (lf 9298113855443775946768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150620029082) (lf 102262098165818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 909832140437930040) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 9002812839971183280166) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 85766739230748) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 9150593980134220103758) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 1044949469739343952) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309863) (lf 945857082320945200) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 8117513249515194957880) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1135001672419442732) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 945860935041040404) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 828737105475076104) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155233928) (lf 702640708586242064) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950966136852) (lf 16643981364) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733373595) (lf 122607894986800) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 9002839851673342902292) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 92362466721816) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 117661971955796) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 891816086688284732) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050849) (lf 1098969576329019430) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 927827290380369948) (lf 319523) (lf 319523)) (node (lf 7315628107) (lf 9298276025712291807322) (lf 7315628107) (lf 7315628107)) (node (lf 136355080077480) (lf 120953527591004) (lf 136355080077480) (lf 136355080077480)) (node (lf 3326259) (lf 108858899480624) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1269899) (lf 3506545) (lf 936852083834486844) (lf 1269899)) (node (lf 96218744414351) (lf 95662343880750) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852499029) (lf 860285396503117862) (lf 7852499029) (lf 7852499029)) (node (lf 8121147479) (lf 8560199052099731406856) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 8264916043329066860560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 116555749425204) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 122610311200816) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 8560199058696801173524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361557) (lf 12214255640) (lf 10537361557) (lf 10537361557)) (node (lf 696393) (lf 16643981424) (lf 696393) (lf 696393)) (node (lf 1892547) (lf 936857580520210502) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7453331375972059414570) (lf 3375377) (lf 3375377))) (node (node (lf 127005338443943) (lf 95668786282536) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 105012487651336) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630956) (lf 6789068426640514777096) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178821) (lf 1044956066809086000) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 9002920932959310135346) (lf 1597587)) (node (lf 10920940896786848227336) (lf 9298113868637915480104) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7583965257) (lf 1004423672310235144) (lf 7583965257) (lf 7583965257)) (node (lf 111225344864161882050265136) (lf 6789167505832317108232) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301723147) (lf 3539325) (lf 9003056051943247773766) (lf 5301723147)) (node (lf 11216124826914660876304) (lf 123156980039726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134471) (lf 91266713640998) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 9002758786880050085908) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838675991) (lf 123154966773776) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 100063074910262) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218709) (lf 990889780932476978) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007711) (lf 801731996492890150) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 123152819290136) (lf 778263) (lf 778263)) (node (lf 5436416071) (lf 1135026961187029064) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1044946177043005514) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 846774590507466800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 9002857885863061717048) (lf 11208351879)) (node (lf 102816082665643) (lf 11543314476) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618231379) (lf 122605479002132) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 74774038839304) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728584) (lf 13087719478) (lf 1044949470007853136) (lf 10035389081661512728584)) (node (lf 33538930286643) (lf 1135007169977434164) (lf 33538930286643) (lf 33538930286643)) (node (lf 16644833494) (lf 990896932791222314) (lf 16644833494) (lf 16644833494)) (node (lf 2056315) (lf 6936777493816350752788) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 8265123208911926280208) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504365) (lf 14227767368) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 945860937456959544) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 8117414160427787976742) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 1134992876326256668) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979607051) (lf 9150548947436481200212) (lf 58829979607051) (lf 58829979607051)) (node (lf 66527500509225) (lf 1099000918584492112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195179) (lf 1098979471933243440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 1044936275868319800) (lf 79791760605869320014209028)) (node (lf 59927477755949) (lf 7896161321232462676012) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056162730178) (lf 1004423673115541524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 7674692286165279014920) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422724115) (lf 927820693310210064) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 117653516124212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 108858027065392) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084797) (lf 7748479269057321205780) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698373275) (lf 963862685005709336) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 136353669906516) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 936852082962071612) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 936842186350526506) (lf 3187075) (lf 3187075))) (node (node (lf 1409192) (lf 85769423749148) (lf 1409192) (lf 1409192)) (node (lf 1495254456089575498) (lf 14965792816) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 7181262891) (lf 1099000919389798492) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 1044946171204288560) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624270987) (lf 3309941) (lf 990895279363031100) (lf 13624270987)) (node (lf 855780147877691534) (lf 1008901980485484590) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879316) (lf 860290894061338662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130791) (lf 936823496532164616) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029701) (lf 95667175669776) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279136297) (lf 119854284357684) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321749) (lf 7248535600) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 936830093601931284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813397) (lf 13825064984) (lf 10805813397) (lf 10805813397)) (node (lf 47834058006599) (lf 1008919572671742024) (lf 47834058006599) (lf 47834058006599)) (node (lf 1089999768121016514) (lf 990900782491205702) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490065) (lf 846770195682263082) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 954855485616848936) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 1004400582565707784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 7748299118475156291592) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 1099005860212703280) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 9002839868166017318962) (lf 155653)) (node (lf 1035927981531652230) (lf 11274879016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465225) (lf 891817738707189768) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 6272640657369000624136) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021451) (lf 3424633) (lf 8117477228414757322822) (lf 11611021451)) (node (lf 26941189365777) (lf 9297978763947629002798) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330785941) (lf 1004413778718703654) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 990866692060708872) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 981863889644191760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279021593) (lf 102266795671606) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057693) (lf 860288695843356722) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 9002956945263654748180) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14832345237) (lf 16643981336) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106405347334) (lf 116555749425224) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7852630117) (lf 108858899685446) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 8117477213021594533930) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3342675) (lf 9002956961756329164850) (lf 1105927)) (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192777) (lf 122604674187272) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679251) (lf 8560054936911655288840) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 3506559) (lf 9002947967751213940810) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 95665028399150) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650839) (lf 122606955397162) (lf 16577650839) (lf 16577650839)) (node (lf 16712130745) (lf 828743699055116308) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642887) (lf 1008885487811231760) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 117660227125306) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197329564) (lf 1098983324385181746) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 945847186716229670) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 756690506821730332) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 8265096221399022469198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 122609103372362) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1044932977064558640) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 8560199078488010473528) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 123156845821996) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512451469814947858) (lf 860290892853379092) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 66528305913909) (lf 801715507710803976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 14228676692) (lf 1044956067077619804) (lf 9731956873)) (node (lf 64324987412501) (lf 589876) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 93465736896554) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 7305739396888977145876) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127819) (lf 837755296490422296) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860061) (lf 16643981384) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 1044936275599810616) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067577) (lf 8560226090190170095654) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 116558702215196) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 1135023662652325972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915945) (lf 115455969452114) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408175) (lf 990895278289027120) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11275411590) (lf 3211631) (lf 891816087560699964) (lf 11275411590)) (node (lf 12684992683) (lf 9298140892434703007788) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 122605479493652) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 7674737322161552801800) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 7822122127965194256400) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 954876376337989684) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 114355585286192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 7674737328758622568468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 954857684640038936) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 138552827412566) (lf 516143) (lf 516143)) (node (lf 13060808272824844976162) (lf 105015977803836) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326211) (lf 7674647268860702900266) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 9298113862040845713436) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1004384089891045384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1099005865245966440) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 1044949469739221040) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 846774593728774194) (lf 155659)) (node (lf 57727649128487) (lf 119858042454056) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 1004413776705437704) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 7453232278088559411208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10470162570) (lf 3539321) (lf 936857581392625734) (lf 10470162570)) (node (lf 62125695688721) (lf 837765195719196718) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416725) (lf 1004418176765280294) (lf 16443416725) (lf 16443416725)) (node (lf 66528440393785) (lf 1098953083654602760) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10470203538) (lf 102264245534736) (lf 10470203538) (lf 10470203538)) (node (lf 12416630952) (lf 119858981978166) (lf 12416630952) (lf 12416630952)) (node (lf 8389369885) (lf 891817741525762098) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609204125884) (lf 1044916484659019796) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270363) (lf 7516782616) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 1008923970718318664) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908965) (lf 936859779543466058) (lf 1908965) (lf 1908965)) (node (lf 3424537) (lf 8117504234619358806058) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1098976173398786098) (lf 4764803079)) (node (lf 15637749897) (lf 837764092583641132) (lf 15637749897) (lf 15637749897)) (node (lf 123709085573265) (lf 860278798225293332) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 846751500763267080) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 13087506460) (lf 9003056054142271029322) (lf 11745222791)) (node (lf 133602945163411) (lf 1008901981559586862) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868629) (lf 1004406082405629994) (lf 16711868629) (lf 16711868629)) (node (lf 16712114409) (lf 936830091722620948) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 927820695592353808) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232471708) (lf 891817741928415288) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056439) (lf 1098969576328527910) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 57729796874249) (lf 9150548944137946316878) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1004418179583852624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 891813885987192880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 8560226100085774745656) (lf 40133852274697)) (node (lf 1053937981860438154) (lf 954857684640268332) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605092925651) (lf 1004413777510744084) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 7674674271766769500168) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14026940553) (lf 1597552) (lf 14026940553) (lf 14026940553)) (node (lf 64325524299797) (lf 14630469684) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 105015306240048) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 8117396136133673811988) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 981870486713761816) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 123159127523406) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 1098979471933562936) (lf 15101305041) (lf 15101305041)) (node (lf 8658034785) (lf 990883184735125542) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813469) (lf 10469900316) (lf 15100813469) (lf 15100813469)) (node (lf 663627) (lf 1008926170815397978) (lf 663627) (lf 663627)) (node (lf 128108541542568) (lf 1099000918718709842) (lf 128108541542568) (lf 128108541542568)) (node (lf 3326257) (lf 936857579513495600) (lf 3326257) (lf 3326257)))) (node (node (node (lf 5033385995) (lf 3441009) (lf 909830486070214716) (lf 5033385995)) (node (lf 61026049777679) (lf 819750793317351470) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433491) (lf 1004396186532397094) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 9002902895471056437256) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 6715389541134645952528) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 113257214492724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 122609640030256) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239958042) (lf 123151745187864) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630403) (lf 15033303136) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1099000917242314812) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 7453313361573549899818) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120682653817520134) (lf 9298167905236374257692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967751) (lf 860280996443275272) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 134155384815724) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 1044950569250865200) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 8117477217419641045042) (lf 1597575)) (node (lf 57728186064937) (lf 138549740404776) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412305) (lf 1004418174752014344) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 747672312182259720) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 3391869) (lf 990900776921169990) (lf 1171471)) (node (lf 62125695639569) (lf 116559910174766) (lf 62125695639569) (lf 62125695639569)) (node (lf 12617996332616565440534) (lf 1044926379995160614) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515448) (lf 7748380189865518874644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14228357269) (lf 116557896908816) (lf 14228357269) (lf 14228357269)) (node (lf 136351858475176) (lf 138550679928886) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 936846585403932722) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 7453250308979743342630) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 1008922871206674456) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 1008926169741606984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 990902975072010314) (lf 7047274567) (lf 7047274567)) (node (lf 3244315) (lf 1044928579286925354) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 8117414170323392626744) (lf 10134560903)) (node (lf 32438747504683) (lf 1135001672419278892) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329751184) (lf 765693306889125908) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880243) (lf 945830694041813000) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 426019) (lf 8560280156475442823248) (lf 1187857)) (node (lf 133053122240658) (lf 954863182198259764) (lf 133053122240658) (lf 133053122240658)) (node (lf 15034138836) (lf 909820589593149482) (lf 15034138836) (lf 15034138836)) (node (lf 17249018041) (lf 81371108605972) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598996) (lf 8265105194513416765456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 9298167921729048674362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 6936804525309719674918) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 954848888547082268) (lf 1826967) (lf 1826967)) (node (lf 7181295691) (lf 9298167932724164952142) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642313) (lf 114356457824336) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 990893079265738800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 9002956965054864048184) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 7822347323339725979692) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361377491) (lf 945837291984273428) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 9002839845076273135624) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 774698303697911824) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 16912449588) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 105015977410608) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 7305757411287486660628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 11274616856) (lf 14698111123) (lf 14698111123)) (node (lf 139100905906333) (lf 119860995244116) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821457) (lf 1004411581171810364) (lf 17248821457) (lf 17248821457)) (node (lf 17249018081) (lf 828755793683021866) (lf 17249018081) (lf 17249018081))) (node (node (lf 352291) (lf 954848888547246108) (lf 352291) (lf 352291)) (node (lf 761937) (lf 1135030259722092640) (lf 761937) (lf 761937)) (node (lf 1925227) (lf 122610311331932) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 1098987168514752560) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1400971) (lf 3539313) (lf 9002947960054632546364) (lf 1400971)) (node (lf 131403384971431) (lf 927837185984856110) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820693) (lf 1004400584578973734) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 909801898767892488) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 774698308261478416) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1008923970718318644) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369947) (lf 127556167467056) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 909808495837659156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 100063074762776) (lf 121506572230805) (lf 121506572230805)) (node (lf 827465) (lf 16912449648) (lf 827465) (lf 827465)) (node (lf 1990891) (lf 1004417079401119814) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 7674692304856976687146) (lf 3408145) (lf 3408145))) (node (node (lf 100616656707719) (lf 7895990182247599030312) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 74773166424072) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 6936642379230459625480) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 120953527566384) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 106662426919046) (lf 3195219) (lf 8117504239017405317170) (lf 106662426919046)) (node (lf 12416524455) (lf 8265123222106065813544) (lf 12416524455) (lf 12416524455)) (node (lf 5436416017) (lf 1044940126038065160) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 6936741458422261956616) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301723143) (lf 3359103) (lf 1098987168515063878) (lf 5301723143)) (node (lf 1466419) (lf 11677859886) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 122606687453222) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554793) (lf 6936741465019331723284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 9664593936) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1116992771199991862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 1004423675128807474) (lf 123709890928797) (lf 123709890928797)) (node (lf 974959) (lf 828753594659766310) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 136347495825432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028807) (lf 123152819290184) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1044946171204460618) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 891810587452260400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 96218878664843) (lf 113261241024556) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026216531) (lf 860285395295158292) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1098953083654111240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 13087752250) (lf 9003056057440805912656) (lf 10035389090457605750792)) (node (lf 31339638579221) (lf 12482723892) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644833492) (lf 1004423674591936554) (lf 16644833492) (lf 16644833492)) (node (lf 8389615707) (lf 7674647256766074994708) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 981863891120898064) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 14362001480) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 1004418177973239864) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8560136018197622521894) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 100066027552796) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694858) (lf 8265123246295321624660) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 108807751488355205487820872) (lf 990907373118521426) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 891816085010481200) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454791) (lf 3342697) (lf 1098979471933669432) (lf 92918464454791)) (node (lf 1351112876781576234) (lf 8043735273822407524396) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 8043744303020015894674) (lf 1044940126843371540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 8117414143935113560072) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570207763) (lf 954842291477086224) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 119852807815220) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 122608834625584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 8117414150532183326740) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 92366493253656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429847708) (lf 138552693194836) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942181) (lf 1004418178241675324) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 990885382684278826) (lf 3195139) (lf 3195139))) (node (node (lf 15302230184) (lf 8265069172313467502620) (lf 15302230184) (lf 15302230184)) (node (lf 1695823) (lf 127556167467103) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 127550597431359) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 111057922768944) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476885643) (lf 3342709) (lf 1044938474891575356) (lf 11476885643)) (node (lf 1071961176664260774) (lf 95665028235310) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804051) (lf 1004406082137194534) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 9002947931467330224136) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 9664102416) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 1135026961187029044) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 14966161456) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 9002947938064399990804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 14227767320) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687899719) (lf 113257214492744) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 990900776048754758) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7453376411968333201450) (lf 3522833) (lf 3522833))) (node (node (lf 819750800968704134) (lf 1008898681950601256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125297806) (lf 860288693024784392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 8117233999950018412552) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 134148204101680) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3375433) (lf 7674692309255023198258) (lf 286725)) (node (lf 1384489) (lf 113260972589096) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 891787499385962504) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 747672308155727880) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119755) (lf 3449251) (lf 8560199086184591867974) (lf 11611119755)) (node (lf 62125695688749) (lf 102266258800686) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319253) (lf 936839988334166054) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 9003001974662858768392) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 1008885487811067920) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511025036863824265240) (lf 9297996782744185028662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369941) (lf 1004403883919212594) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 8560280123490093989908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730837) (lf 16912449560) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504451858438) (lf 1117009263874179144) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 893029) (lf 122608834936902) (lf 893029) (lf 893029)) (node (lf 3326229) (lf 8560199070791429079082) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 9003001997752602951730) (lf 1006706695)) (node (lf 128104447402121) (lf 783720897994670124) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750363153) (lf 1098983321566609416) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 765686710691774472) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 3539327) (lf 8560235117180634153034) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 8265069182209072152622) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 860285396771553322) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 846758097833033748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 79172353982480) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 119859250413626) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811344028) (lf 1099000916571226162) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105583) (lf 990883183661023270) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 774704901304713244) (lf 1826977) (lf 1826977)) (node (lf 7047094345) (lf 954876378217087054) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 1098989367538212938) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 97863783039024) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3514795) (lf 909828287046959160) (lf 1122313)) (node (lf 129205167055019) (lf 11543642156) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668838203410) (lf 891794096455729172) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727329169461) (lf 9002812823478508863496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940559) (lf 14362894422) (lf 9003056064037875679324) (lf 14026940559)) (node (lf 33538930286613) (lf 13825065012) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 122606955888682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 7453313349478921994260) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 10469212184) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 16912449608) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976450695200) (lf 105015709368376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 936839989206581286) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830169) (lf 117658213859356) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 8265123247394833252438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835899561) (lf 122609640243282) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506479) (lf 1044938474622779440) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11275468937) (lf 3285391) (lf 7674755365147364638780) (lf 11275468937)) (node (lf 1548461) (lf 1008900882047959084) (lf 1548461) (lf 1548461)) (node (lf 6241820755) (lf 1098983322371915796) (lf 6241820755) (lf 6241820755)) (node (lf 1117027414004498644) (lf 8117459179931387346952) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161191059) (lf 756683905725431824) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 963883575726948404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 122609505796144) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 8117459186528457113620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478020867438799962132) (lf 11677319192) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564859) (lf 123159932829786) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 103361341546556) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 801734199408476202) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 981870488190664732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300615) (lf 860278797419986952) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764498567338) (lf 1099005860212703327) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359035) (lf 114356457701424) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 9518673074317735018500) (lf 3359055) (lf 9002857882564526833714) (lf 9518673074317735018500)) (node (lf 31338833174537) (lf 123156577386536) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 936823495659749384) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 7748380183268449107976) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11543904394) (lf 3187075) (lf 9002947965552190685254) (lf 11543904394)) (node (lf 26941055115281) (lf 9297996778346138517550) (lf 26941055115281) (lf 26941055115281)) (node (lf 134705007206549) (lf 990896932522786854) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 747678905225494548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 116558702747794) (lf 9297996761853464100880) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 123157516910646) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890978005) (lf 1004411580500721714) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 9003056024455457079316) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 138546787188760) (lf 270359) (lf 270359)) (node (lf 127007486173319) (lf 117655261069384) (lf 127007486173319) (lf 127007486173319)) (node (lf 2007269) (lf 1004417079669555274) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 8560226092389193351210) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 7305757431078695960632) (lf 2617368583)) (node (lf 128105521160329) (lf 11543150636) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034097870) (lf 747678908379611156) (lf 15034097870) (lf 15034097870)) (node (lf 16443662547) (lf 891787497708060680) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 13087604776) (lf 1098989367538319434) (lf 13892706439)) (node (lf 133603213598867) (lf 1135002771931398190) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950551) (lf 891817740988891178) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 945837291111579668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31337759285257) (lf 7896161305839299887120) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 138550948364346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 891813887665029176) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 8560090982201348735014) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 819740897712701468) (lf 1826971) (lf 1826971)) (node (lf 12101532530700077023240) (lf 9298122896727891165262) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 990906280049344592) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 909828284765110320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 936849884811231288) (lf 40134926016521)) (node (lf 1053944578930204810) (lf 94565516771372) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 118211795902611) (lf 936830092729516052) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 7748461248061741924360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14027071633) (lf 16644595832) (lf 14027071633) (lf 14027071633)) (node (lf 11363464596172608782356) (lf 15033172020) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733439131) (lf 122607492284464) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 8560117993903508357140) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1008892084880637976) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 13825343566) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821469) (lf 1099000916973879352) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 1044926380263669798) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813457) (lf 136349911810076) (lf 15100813457) (lf 15100813457)) (node (lf 761931) (lf 9150593986731289870426) (lf 761931) (lf 761931)) (node (lf 1117020816129425576) (lf 1044956072647655516) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162419) (lf 990900775847247920) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033517067) (lf 3457393) (lf 8117504244514963456060) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 837765192095268910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933397) (lf 105014500917286) (lf 5704933397) (lf 5704933397)) (node (lf 8121147507) (lf 7674755336560062316552) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 94567664025616) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 981901273039798324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 120959097602096) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 7674755343157132083220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020038606868) (lf 7516618776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 136354475212896) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 909835982755938374) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7674674290458467172394) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858267791) (lf 765686709819359240) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 6124985639985762959368) (lf 7584194605) (lf 7584194605)) (node (lf 3350935) (lf 115455969345584) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 8560199075189475590194) (lf 1204363)) (node (lf 57727649128457) (lf 963862685005971496) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 990896930509520904) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 9002758780282980319240) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154255887) (lf 3416479) (lf 9003002008747719229510) (lf 3154255887)) (node (lf 11216124826914795126824) (lf 117659421818926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104422856248672278) (lf 1044957720237375526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 8560036929110215540756) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 16644513960) (lf 954863182198407222) (lf 16644513960) (lf 16644513960)) (node (lf 121510733455517) (lf 1004418177570586674) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 8560054953404329705510) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 116555749425176) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 119854284357704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1004423676739420234) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 1098971775352274986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 8560136028093227171896) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15034097808) (lf 105013292957716) (lf 15034097808) (lf 15034097808)) (node (lf 16846315731) (lf 990866690986606600) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 1597492) (lf 990906274479308880) (lf 26939175854089)) (node (lf 133053390676114) (lf 1008906378532012084) (lf 133053390676114) (lf 133053390676114)) (node (lf 136354475983060) (lf 936842187357421610) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712016057) (lf 1098959680723877908) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428896601853558792) (lf 9150548910053085855760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 1135009369001164858) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 936853738202202168) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8560118003799113007142) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 1008892084880834588) (lf 1564815) (lf 1564815)) (node (lf 7181393995) (lf 8265105231896812109908) (lf 7181393995) (lf 7181393995)) (node (lf 66528037642281) (lf 122609506025552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 1044936275599491120) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 990893080339775544) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 8265069181109560524844) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605092909203) (lf 1004418175557320724) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 7305757404690416893960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 79168327057424) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 113254932742196) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 122608163455024) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 7453331363877431509012) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 92363808899096) (lf 12550627467) (lf 12550627467)) (node (lf 103916332482716) (lf 123159530176596) (lf 103916332482716) (lf 103916332482716)) (node (lf 15101206689) (lf 909830485197799484) (lf 15101206689) (lf 15101206689)) (node (lf 141304157634784) (lf 846770192460939306) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 417827) (lf 981870486714122268) (lf 417827) (lf 417827)) (node (lf 893009) (lf 9298276029010826690656) (lf 893009) (lf 893009)) (node (lf 7449976939) (lf 1098999268176199772) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 936859778536783920) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1663115) (lf 3178869) (lf 9002956967253887303740) (lf 1663115)) (node (lf 131403384971407) (lf 954858784151732270) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 860288695038050342) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 8117504215927661133832) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 9150359758868735950864) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 117655261069364) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 127550328922160) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 9002920916466635718676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684861595) (lf 12482723864) (lf 12684861595) (lf 12684861595)) (node (lf 1459221260487163908) (lf 138555109113976) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1925315) (lf 945864779774967878) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 8117414162626811232298) (lf 3440913) (lf 3440913))) (node (node (lf 127005875314855) (lf 11274715176) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 122604673695752) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 7305577260705321746440) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 1098999263142838320) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1409359877) (lf 3227987) (lf 8560226096787239862322) (lf 1409359877)) (node (lf 11342766217) (lf 783720896652492844) (lf 11342766217) (lf 11342766217)) (node (lf 7584096337) (lf 1044909887320743944) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 7305676339897124077576) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301985295) (lf 3383707) (lf 8117504252211544850506) (lf 5301985295)) (node (lf 32439284441139) (lf 136351119769646) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134423) (lf 1098983323579875366) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 7453250299084138692628) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159251) (lf 136349106503696) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 12482838586) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 1044940128856637490) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 846767993437683750) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 138546787516440) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 138546787516488) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 1044957722653294666) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 936846584397054000) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 129204361732267) (lf 116559775957036) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618214931) (lf 1004400583371014164) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 7305712368694143107080) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090458612408334) (lf 589859) (lf 1098992666073202768) (lf 10035389090458612408334)) (node (lf 64325255864371) (lf 102259413696564) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 1044940128319766570) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 7748434233061047418900) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 1008885488885170192) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860085) (lf 14630469704) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 990896933730746424) (lf 1827023) (lf 1827023)) (node (lf 1827007) (lf 846767996659007526) (lf 1827007) (lf 1827007))) (node (node (lf 2214830105) (lf 102265050841116) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 9150566961834990714964) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820840) (lf 1004423677276291154) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 909830483788398640) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92368641532038) (lf 3178861) (lf 7674737350748855124028) (lf 92368641532038)) (node (lf 1351139265865949226) (lf 9298113870836938735660) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8929188018558074372242) (lf 1044916484390510612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 8560136001704948105224) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 79172353589264) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 123151745351732) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 122609103093808) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 8560136008302017871892) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1286173) (lf 1134999473395925016) (lf 1286173) (lf 1286173)) (node (lf 138551150084252) (lf 123159664394326) (lf 138551150084252) (lf 138551150084252)) (node (lf 827427) (lf 990896933999181884) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 1044928579018031146) (lf 3219847) (lf 3219847))) (node (node (lf 15302230184) (lf 927827292662120476) (lf 15302230184) (lf 15302230184)) (node (lf 44535523139655) (lf 12818677855) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 127556167499880) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 1098989367538040880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624369291) (lf 3252619) (lf 9003056046445689634876) (lf 13624369291)) (node (lf 1071961176664260750) (lf 1135002771930906670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 891803992060379174) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 8117513223126915891208) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 79169669464080) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 123152819290164) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555767837) (lf 134153237332016) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 8117513229723985657876) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894365) (lf 14630469656) (lf 12684894365) (lf 12684894365)) (node (lf 47834057990151) (lf 963886874261880904) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1044943978019749958) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8560181056392919564330) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981531660455) (lf 92366493351976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125265038) (lf 1004403881100640264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 8559955857719852957704) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162439) (lf 6936804531906789441586) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 7748479285549995622450) (lf 90119)) (node (lf 31339370061863) (lf 116559507521576) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965263) (lf 1004411577682149384) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 6789149491433807593480) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119761) (lf 3473785) (lf 909835983628353606) (lf 11611119761)) (node (lf 26941189333009) (lf 8043618181331607306286) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443482325) (lf 1004417077253636134) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 1044909887589253128) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 79172353818640) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94300641405253634983526424) (lf 12214403126) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241820701) (lf 860290894866645042) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606779068) (lf 990873289130475540) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14832607389) (lf 116553870278680) (lf 14832607389) (lf 14832607389)) (node (lf 12027736550504854511622) (lf 1135023662652096584) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 958565) (lf 1098987168514957382) (lf 958565) (lf 958565)) (node (lf 3375385) (lf 909820590465564714) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1044932977333436466) (lf 1543577607)) (node (lf 12416524425) (lf 783720900679024684) (lf 12416524425) (lf 12416524425)) (node (lf 62127843385361) (lf 1098953083654496264) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 801715503818473480) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 13087408144) (lf 8560280153176907939914) (lf 11745222795)) (node (lf 102816619585683) (lf 981880383795314734) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 860288695306485802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 891794094777827348) (lf 17249018101) (lf 17249018101))) (node (node (lf 963870385950048390) (lf 7822347307946563190800) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393259) (lf 123157785346106) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 860290895269298232) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 1044926379994775590) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 94568469331996) (lf 1269911) (lf 1269911)) (node (lf 5436416009) (lf 8265105228598277226574) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1099000918181838922) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1098976173398310960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 9002920936257845018680) (lf 13745036271623)) (node (lf 837765199746654346) (lf 136350985551916) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12470512453668972421138) (lf 1004411578487455764) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676557187077582389332) (lf 6936804508817045258248) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697059465) (lf 14631329882) (lf 1098999263142969436) (lf 114908697059465)) (node (lf 64325524332597) (lf 14227767348) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1098983323848310826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 85766739034136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810925) (lf 116562057658446) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095471648) (lf 122607895412792) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 9002956955159259398182) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 119857237147676) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 981902374027870294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355080093924) (lf 1098993770618060882) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178801) (lf 103361341259824) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3375473) (lf 8117477222917199183932) (lf 1138699)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 1099000914557960212) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 8560181037701221892104) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 92368640737296) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 981897974504865844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 115461539381296) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419804) (lf 8560181044298291658772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164982626875818004) (lf 426008) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564855) (lf 14630649946) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 122608163848252) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 9002812842170206535722) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553314) (lf 9298140883638609985564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967755) (lf 747672311309844488) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194667) (lf 134153237332076) (lf 7584194667) (lf 7584194667)) (node (lf 3391803) (lf 1098992666072973360) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 8560181060790966075442) (lf 1138823)) (node (lf 57727112241161) (lf 11275206696) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 1004417075240370184) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695729) (lf 8117315064743311228936) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11544002698) (lf 3219847) (lf 945864780647383110) (lf 11544002698)) (node (lf 62125695672361) (lf 11677532206) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364884) (lf 1004423674323501094) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306077753) (lf 6936723450620822208532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14228299922) (lf 9664266256) (lf 14228299922) (lf 14228299922)) (node (lf 16644513974) (lf 12214730806) (lf 16644513974) (lf 16644513974)) (node (lf 139103322218715) (lf 1004413779524010034) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 1098959680724369428) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 1008919572671741976) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 1117010363385823304) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 945866978798223434) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 936842188229836842) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 7453331383668640809016) (lf 4765048839)) (node (lf 1044936279962468488) (lf 954857684640104492) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027440272) (lf 1004393986301149204) (lf 14027440272) (lf 14027440272)) (node (lf 16443662515) (lf 909801896485978120) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 13087637548) (lf 8560235120479169036368) (lf 13892968591)) (node (lf 102266796662930) (lf 837769590141796404) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711950549) (lf 891806191083634730) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 990873288056373268) (lf 16712114361) (lf 16712114361))) (node (node (lf 84626873552489231146975240) (lf 954842293356625936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 954865381221662778) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 1004411580903374904) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 801732000385220646) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 10469408796) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 8265123242996786741326) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 990906273606893648) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227943) (lf 936849882931986480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 9002947957855609290808) (lf 40134926082057)) (node (lf 1053944579064422538) (lf 1116987273641525292) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 1004417076045676564) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 8560117987306438590472) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 114909770817673) (lf 16913031292) (lf 114909770817673) (lf 114909770817673)) (node (lf 93091568025198314593337364) (lf 917556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 105015708942384) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 828743702544842772) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 85769423388696) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021037) (lf 138552290541646) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 891817742196850748) (lf 15101304993) (lf 15101304993)) (node (lf 17249050873) (lf 9003056034351061729318) (lf 17249050873) (lf 17249050873))) (node (node (lf 123156108116112) (lf 138548935098396) (lf 123156108116112) (lf 123156108116112)) (node (lf 893003) (lf 1135026961187209306) (lf 893003) (lf 893003)) (node (lf 136355080093864) (lf 1044956066809110620) (lf 136355080093864) (lf 136355080093864)) (node (lf 3309875) (lf 1044943972181000240) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1171595) (lf 3482023) (lf 8560226102284798001212) (lf 1171595)) (node (lf 91277957943850287122137102) (lf 11677368366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 122606686961702) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 8117477194329896861704) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 774698305577123856) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 1008922871206674484) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 120952655151152) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 8117477200926966628372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020239958036) (lf 138546787024920) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1004413780866187334) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8560118005998136262698) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196615) (lf 783718697629237288) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967695) (lf 1004396184519131144) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 666607514862911496) (lf 8389500973) (lf 8389500973)) (node (lf 3547567) (lf 1098993765584617520) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 909824988512075826) (lf 1597579)) (node (lf 57728185999369) (lf 1134999473396187176) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223433) (lf 990866691188293640) (lf 6510223433) (lf 6510223433)) (node (lf 111225898279995991999184976) (lf 765686706665242632) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301739535) (lf 3506557) (lf 1044943972449714246) (lf 5301739535)) (node (lf 91882494582086001678942224) (lf 119858445107246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104422856248573974) (lf 105014501408806) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 747678909252026388) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 119856431841296) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 981884780365283382) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 990896933328093234) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 765703203366191142) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 1008926169741606936) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 1117012562409111624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 1044946171204288575) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 828760191729549360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 846777892263657528) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 102266124582956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 81370236190740) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1044909887320358920) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 4832264227) (lf 9003002014245277368400) (lf 44533509398537)) (node (lf 1089973376620322962) (lf 100063074762804) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16644751572) (lf 945849386612178986) (lf 16644751572) (lf 16644751572)) (node (lf 9445854497302812360888) (lf 6789203541226405904404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598984) (lf 9298122862643030704144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 13825065032) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 936849883938816056) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 7674692302657953431590) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 85769423585308) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 963886876006727764) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129453998121) (lf 1098992666073096272) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 101162317971504) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869320014209030) (lf 3228009) (lf 9003002001051137835064) (lf 79791760605869320014209030)) (node (lf 59927477723179) (lf 927836088755142700) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361344659) (lf 990873288258060308) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 7453331357280361742344) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1812111379) (lf 9663873040) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 116553870278708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 108864469516336) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 7674692292762348781588) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 927833887449874456) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198956) (lf 14227996756) (lf 138551150198956) (lf 138551150198956)) (node (lf 9445746397716005126304) (lf 1004413780195098684) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162371) (lf 909820588183650346) (lf 3162371) (lf 3162371))) (node (node (lf 15369347241) (lf 1008892084880998428) (lf 15369347241) (lf 15369347241)) (node (lf 893021) (lf 1135043453861691504) (lf 893021) (lf 893021)) (node (lf 7315742763) (lf 1098999263142862940) (lf 7315742763) (lf 7315742763)) (node (lf 3522869) (lf 990902974870536240) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11476787339) (lf 3277173) (lf 8560280145480326545468) (lf 11476787339)) (node (lf 131403384938639) (lf 981880382318608430) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 1004403883113906214) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 8560226073697495678984) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 783705503489703952) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 1008926169741606964) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 12818677808) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 8560226080294565445652) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345243) (lf 589848) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 963883575726948424) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1004418178912763974) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8560136020396645777450) (lf 3457297) (lf 3457297))) (node (node (lf 127004935774343) (lf 92363808997416) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125297862) (lf 860285394489851912) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 7674512142180183867400) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 127550597431344) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 73733) (lf 3277139) (lf 936846586276347954) (lf 73733)) (node (lf 15637749927) (lf 6715398563727063498796) (lf 15637749927) (lf 15637749927)) (node (lf 6510223377) (lf 105012488142856) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279994892218925104) (lf 7453250292487068925960) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956875) (lf 3408255) (lf 8560226109981379395658) (lf 9731956875)) (node (lf 63225878437907) (lf 138550143057966) (lf 63225878437907) (lf 63225878437907)) (node (lf 16577650887) (lf 1099000915765919782) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 765693307761541140) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 113262180548666) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 105015306715186) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138689183988937637950) (lf 909818389160394790) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 756690502795198492) (lf 1319063) (lf 1319063)) (node (lf 57729796874311) (lf 1135043453861691464) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 111063493083210) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 945853783786012720) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 7674755362948341383224) (lf 13355901063)) (node (lf 102815948431499) (lf 117659287601196) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512453668972429395) (lf 860288693830090772) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867093) (lf 7674647250169005228040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072136) (lf 1597512) (lf 9003002015344788996178) (lf 82209907429036952849072136)) (node (lf 33538661834773) (lf 981886979388424244) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 1044928579018416170) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 9002812830075578630164) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 774704900767711256) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 15033172040) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1004423675531460664) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 8560199068592405823526) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 10469572636) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1008922872280514644) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807456308923179341512744) (lf 1044950575089516626) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 936852081955274800) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9664798854) (lf 3244397) (lf 8117459208518689669180) (lf 9664798854)) (node (lf 12684992683) (lf 8265105209906579554348) (lf 12684992683) (lf 12684992683)) (node (lf 8929206032956583854226) (lf 105013293449236) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 846751503984590856) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 702640710196887568) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 7516782644) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 114354578513968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 846758101054357524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025429) (lf 94561490010136) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 14362214486) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1004423675799896124) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 93465736511530) (lf 3227907) (lf 3227907))) (node (node (lf 1867944) (lf 8265096193911231774748) (lf 1867944) (lf 1867944)) (node (lf 100949364644900102929465414) (lf 860268901815189512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250187) (lf 127550597431391) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 945870276460675120) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624500363) (lf 3375481) (lf 1098981670956924988) (lf 13624500363)) (node (lf 1071961176664227982) (lf 100067235512366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 1004411579695415334) (lf 14295916693) (lf 14295916693)) (node (lf 16577880279) (lf 9002956938666584981512) (lf 16577880279) (lf 16577880279))) (node (node (lf 83417800140907063963435012) (lf 927820693310439440) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 1135030259721961524) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389402717) (lf 134148203995184) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 8560235087493820203028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832378013) (lf 15033171992) (lf 14832378013) (lf 14832378013)) (node (lf 12027736550504854519879) (lf 981901273039798344) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7852597349) (lf 1044943972181205062) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 7674755355251759988778) (lf 3195157) (lf 3195157))) (node (node (lf 1035923583082487942) (lf 100066832859176) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092016033906830) (lf 860290892048072712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 666607518889443336) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 7674674294856513683506) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p35309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9a175c36705d50bb61b382ec88b30dbc22c433586ca0cd2197c365065d0cb61b2832c88c30dbc230445b86de116a1cac36b0729129e29d84a685cb0d9c17242e986ce0ba2334c0a70cd10e5e1b5839687270dac1c9438f86d60e3a1c8c36b07210f161b683c4878f0db41e3445f86de117a271c53909c5137e29c84de89bb14e426e44e18a72138286dc36d21b5155e29b8556a3eb0dac8fa51cd86de473290bc58d03bd44ae1b3912aa3070364151918302094856068803903fd484e0999211907e1e2e442878aa41f0394088520d84f202ac02ec0a300b9482e0108374a413122c33152078ade19823dac8850f6920b6422882c8fb722143ed520583fa480e2b281dea403192c8ffc37523fb1fe443c4e9981b24772749ce931d3147ee2448112a3f31e0c43c51f78e7e09dc0dc51f5808216a41cb51f38156029c00d51e3a2ca478a869c15521a547c6146828f123547be4bb8b0705ee280a22ec36f08b93a4e23584771d25473e8e791ed8aca07728f5c1c1108e05a43cfc7ef0f3d47a60a286bf087213128f3c6c7065d15262978548a3cb20fc441c8851105478e29781c109fa151217cc2f912a60bec4ff42f986060be44b851e196ae2d7c21c8b668b93167c2e450bf9e1211b485f51df8e461cac38051dd8042040c7a3d19906e9117631c845c96232c444c14e999d3211b47a351db98ce11b46e550759dc211b483a51d99d6a11b47f7445d81de1172198c3650661475e01a805c8f7b1fb43de4b1194220bdc58851d581ca117a8e9c53b0a6e12d28e8c7250e0d473e01a8200a39b14e429d8458a397169c2d1873ea39308e419742a383aa0a8a8e3c28b153947161b780e508b9470e3638330a3830dbc22e51bf8b2600ac2e0805510b321643b6c8390ed946f61b5859d072546ee2cf81fc86670d9419951b986ca1b1c19951b78bc601fc12651b58e861904375427f86d209fa8d9c58d03c146c62c085c0a35f09ec302c6050c0215e28d6c3a90b020dd28d5c21b05d2080a8d4d0e523522ac417d8ad0a35343944b34e139c2638e41058e86a34f0d94315862f065d46960e9806d046d468e13281e08ff320e43fc51a18b1a19823c1c8390f05467e3578314a33b1bfc8cdc4870cc546663fd87858fda1e1273ece7d08d63a128cbd19708ea11a473f51979cfa11bc74251958ada15bc36951938ace15a4369519181fa05a2809d01306323e0a1fdc537085602941fd518f8852071c04a8777908221bc3bb80bca31b17e41b1828b012a09b28c5c7450d7617a427986ed0c364626449889510d1461e2fc85eb0c354616297874d0852151a385c087010a1c2c01c801aa3071f343be5181a2c21d3c39f517f86d614f429d8396a2fb07348af517b80da08d23e6c88d0f99299e2f685e914cd45e614488f8a2ef03bc23042d786c20b5a8bac7690fe545ce1b5803b015e0e5a7b1c1d303aa3d8a875c2db21d545c600d90ef05560ba28b7c26103b945b603a83c2a2d7053c0a583c2a2d314ec878801b029206e23e0c89d0f81459e297854702ce459641e9163912a1e5a8b0c6c30d8215e28afc0a301a145762ed8608a2b701d41e251599fca455e1e78fd49cdb39e41e78e6ca2ab1b1428b8706a2a7050426351518bf20a2430e51058a7a02bc882514f80ea0f1a8a6c6c9089e137a8a5c51722930d4c3844843908a210a8a3d1090035451635f81450635450e32c8704a28318e407782b2a27f18a42bc86790cc944f6161847701b2041289dc597005e0e123b4c88f0ed144e60c3808e8f0f209c44e8786a26f1d643f851358ad615941c95133864a06e2898c0cb0119217e43e885ea25f05f40648088a25b1b8432647618ec221dc326512b8d0e049417451298c6e1b4415a512788de036c082478190ca1e02892c69b0d4a1cfa891c1190ce2448609b911f8d2e44763c788451111446e2458112a2330d8408b867305b21a5c3ec889d10fd445e36284dea22b162c0ed511380e60222888c6a10d621cfa886c36d2219443e884810aa21b178c03f83c4a21740dc10d8f3c90031b3c1974005800a000c400510981c2037c0dc510784360762880c7cd111a21d23d5d1010f55441630383fa84fb0da413e50cb8a7a181c1ff470b82e205e404281b901be432a384c7090e421c2a865c08b003605c40bc90ca9003189415147b38a7a0fea3b2c7650f651ff641c88008eb31d643fe51038ffa440644688528f6f22343db481f8ec2207a87fc593070521562e0875d8eba215287ec5c10abe191a3ffc75d0ffd1eb644787ac84f30da413c50fb8f5a223c3dc50f9911a1eaa3ddc87d0f7543de072847f022143d642090f390de1dda878c11f0246006a877c121023a006a876c6c5029e137a875c041040143a607182b2a1cf016c00d46698e521c9411d827c8cc719a42b48662a1cb439418082f512e1439658882f31305438e19c8b20a1c3185430990589ceb0f5c73a50df81c6437631782b2a1b7052c0a783c6a1b31c9c392836b06da0ffa827d0d921b63ffc160904ea1b70b1c15c9020a1b3401481882bd20e5435e00985710405435616d830e855315bc1548202a1a71ca4390823f0665434646588a7051622c2867d0cf0c2618347e250cf9f8e185483d4929a19e24a4492cb9b083e2492494c4170836100c49450cf883210742038b78a19b00e4865c03d0371) (ReplayFast.packedGroup 6 0x4bee4098840a5f30a748a252f582364bd297bc0e3055d4bd6299835f0cea0a7416b87df109d4bce230848ea30f1d1c8c352f184fe07bc0fc8310a5df47cc13f52ed86de0db426e52eb815e09fa974c67505ad4b2621292c8a5cf44148db91e8a5cb004408552e38c8a03f478452e18e8a06fc2f59142a4d749ac40852df8f2e205a96ec15303714b6e390872509c206a43d952d98e461c949674899827e1af444c816aa5af1e2c3c946eb8a061baa96ac60f20394b4e11d827ca5a31d743d452cd83da09ec13c873325994b3e0f6827f259b06bc17552cb847247a605791e8a5930bcc93352c78eba1fca962c04503c616b411752c38e621c1a960d109021d49fe1b2927ea57f459c00d517ba2f6151295ec1a901a14aee2f187b2a57300fc25085a5072948960de80f7027248940b352b781c6043a95ac5670ae61992953c23f254d4ace77c847721794ac6418883ca55f025c05e52ad8b1a1992955c5e924e548ee3a8923aa4931cb492452a983f24a9e153801aa54b210c2a3414b8292052c87352a38a9638d2950c23923714a7e0a4814b00354a7608b8136a5370b8415947a1a1e61e8294cc831101d46b62db804d23594a5e0a691b8a52b05240848188a52715249088138a5231c8c3958706a51f122c087528b8ea24a2a946c0e508fe043a945c6c70e0d4a2610f85c8a50f087c90b52858cfe1cfa941c3b1250317ec1f0527f8d960cc493ec6330e7d49ee2fd826ca4f300dc02f52778d9e0cca93ac6c50a1e1c1a939c0950bf2450a938c5030e8e151a937c2390e421c9419981a92491463e145918ea4db1cb41994807900e2102935c82b092d02fe02580bea4d31bb444b88430a81499e0e3804b24cb15249088136a4c709e413f8601049949868b1883d0a85497e02580c121ea152292ec6bf0762131a92dc23d0bc9496687782eaa4af02741f152558da2138a929c0830035494633a811b092d493e0e0922ea45b17dc91642ad8d9605441568334a49b025c05c524b8146492611c827c911b17a43a2850b02821aec1d886ed111a131a923c7990f1604ca922c82f0f292266376879f8f3e2262921c1450d7e0c723cdc79b017949060a284c6a47f00d40ff523d8e8e13fc2f79187a30e151a91dc1cb0a3a155a91cc14f09c148de2fb83e0a46b16a41ca521f8d76131a446c7ed112d219e911861a8e231af444685f90466219c3e087e5243e09b230fc1590da2138230cc61f0e221862919c1c10a8d48c6051827ca45f45940b5522d812e0f82915c075011d48a60b591650a8d489e2fb837907c548968b18788a44747dc2a4522186f20eb290fc1950639487621c84c4a3ef210c438513da27a02fa8f4c60704f947262fd826ea37f20341f145cd8b3a17328d7c26503b146b605f913d0c391e6e879879aa357207c3fb51878dda45ee431883ca2f343d405f47a38ff21e8a3dec7bd0f4945c62c581dea2cf00c401981b8a2a7066c4255143817a186c89ec77b10e544662c392008ac721442b150fd8d7620e2588c097017d22960538278914703bc31c82b491430da48fb489fa35607fa44ec36722e1226e2bf90fc912b0da48d74893874646fa447c1c122cd22363a29186910b0bec88c487d8a6247a243bc01f235921be1b491c885f30be4588486d852645e2422c5d922f520e62989152906b008489e47ef8e9e450a150c1d5054109b61b1826c846f074c11b423583a608d22a3c52f0a8d0b661b082d883d707440f541e783a2079a0f4c1d103d107960e881e484df0d8c13742a583aa0a92263c531098d0f8629a83e08f2f1fbc3cb47df8fde1f7a3ebc7ef0fad1e463f787908ef71fbc3bd419b908a066a3cec8450f39205642288148fdb211441a4779908a1de23c7c8450f1d00363f6800c8f971fb43e5476f8fda1dba3e8c7ed0fa1208641c882090cb21bc436481390de204a403c86f100d209644288248fab22143ea482b910a20aa431c895112520c644a88309017225440547e7912a1f9a3e9c8950fa51efe44a87be909322744244763913a1d8a417c89d105d209e44e8826901b227440647e5913a1f923ecc89d0fb1214643288768fc721943f1414790fa051a404c87d10111f2643e87c88bfb223c2fe47a7911a1e9a3abc88d0ead206644688188e3f228438f484f914a1c7a426c89f0e3d212e451871e9093226c38f45fd90c617f22b1c84d0ac51ea642585628f4f21242b147a590a2158a3d1c84f0ac5066e3d3819a8f431e940cd47978f52066a3c9c7a303351d8e3d0819a828f1e4c0a3400d8ec600323afc75f00191d6e3ad800c8eaf1d5c00646eb838214bc2a3883d112a1e5c09f816911261af4375883b243722743f282c306370d7c18d431d86be0c72262c531098912562998494892714cc24944978a66125a1efc53507bd0f8e29a83e28a8b14bc2a245418a5e15022a1c52f0a85473e10e91cea433087c88a51e786ca479a88bc539222d475e10e91d6a3a31cb48e851c386ca470a8eac36f23a943ae2d490eaa30b071c8c251a58bb246928b5c36d22d545b61b6916ca2ef18e48bb514f86da453a89ac037226945161af9144a2b70db48ad514d8a724532400c365100143b628b90ec84f70da413d43ff8a7a0ffa26dc53909b50f261b683c887870db41e143c186da0f021fcc53d07f10fde29e83f687fb14f41fe42e786ce)) (q (ReplayFast.packedGroup 6 0x7de1b3836921ae1cc439d873d001e00440fb808b238215e4876938d0bc90ece2c9875907060f6c1b383690ade18842b982030f4e456c00783b31b3e32c260dc59306ce1fcc3ae8c1aa3db0bbc9c94c1b983646c26dfc36706d248123d4c1fb27aa36fc10d820526b24e441b3836918061ea49ca801f23da34ac01580530166023400793a3040547b66df821b23d94e8e2b281e0a5a3189496853a185f628d28f6c72906ce1cdc8d991eca72b46cc9ac8bfb27271ca41b3873723db1adc8d44dbf86ce0da48f681fc98070e6c1d48c028f531dbc42d87a903c135f61b391a898371a248d447a9a7221ca41b3873706d215942c681fd040a086c35b91a90b1f35146958593274507ee0fd872906ce1cdc1b481e10aca16340fe821b0d6e4f120fdcddd27aa4e8465e81d3272235f49ac8c1b073a00ac1b383690bae4e4c9e9820503f607f49ca800f0ada163c68e83cf1b320f141e383db07061ffc3d4862707ae36fc2648dcca7274e8465e93911afa4d6460d839d00560d9c1b487670eb20f3c6cc8265275635840fe939327664ef468e53d3a72235f49ac8c1b073a00ac00f805500a602cc1eb83cf1b9a36649e980751a82022c096818318b54e869d08d99079e37729eac5810b0a37729e9c36706d2086c90253bd85724ef29acc21d26b14f462a58430a79f046499593cda23a04ca9e5c28b15254f2624884b6a78f132422c53c586ce46a41878d40a7870d9c1854e9988ee3a629e0c02b00a94efe3478ad0a77b0d9418c8abca77715cc33053b98c5a1216072848523814ede008810ea72b0d941b3836903f607f40089394a76b00ac0968054a7670d941b3836927630ac4157856f275f004410153ad80e6093a9d5c56d0b1e456c1ed8382a753032c9d3c54b08694e963448664a74734ac667839b27394e861b28369273f178c03f824ea73b183c2df4d9f8b261d643d390ff0bb2175c1ed83c51b3d4e6e2eb87a6a733086c0ef53978ada0f129cac56f056d4e4e10d8d408eb71ffc3ad539186ce0da49c7c5a90082080a9c6c36706d20f041e1856d001e080a9c5c05f2713003c045437f8b260dfa9c3c4c9229d4e0e24c9381806e0e5264ec54b096531b60968c6c992f18b432f4c9186ca0d9c63cc0ef0c720ada63ac54b097531c642f85f098db0d941b4897512ca08cc4b04c6986ca0da49b64c2b825a254a5f2c10323f2192a186cc6d18d230ac64e8c7918e20c34114822b18ea4e045f24c6d98da31a46158c9d18f231c46488c96a70304b44b34c9d993a1cc41b2872904ca468c1aa858d26df061c3804c91a6de324264ec36504ca0d5a638c36506ce0b2c15f8c9d18e2323631782b098d3325c6468c9d06ce0d9497b8c710e621ca49c08c6906ca09941aa4c69991a0d9c1b292f718e21cc43948369270607842b38249192e31a49c381850e020d5a9c1cc9706ce0d9497b8c71191a4e0c634830d03ae468c9c3cc9d0e620d943948c790e060b04370938586322b029c1cc9d0e621ca412f8c9727031c0c63c82c126ff1b845694c8d991a325a9bec54b0a5532361eb8c8d26f712340c18112a6f3005408753778b1219929bac36726e71abc1875371830604429b7c60f159d4db60398246a6d71a2418753698746164c9b3c02b07094d8e1cd859323614d86242935f81ca043a186d21726be0d9c64e830d18562ac49ae82c318e10c3664e836506ce4bdc9b18c7103be0af42c58c7526c20c329b2c6250c954d7e1b3830b26be31d44fa82f712cd4d8e64e836703be162c648936115a20c343478c74a6c31ca41b3873706161ada9afd35d18e20d9c90b8c9d057a0c2c63a535d86ca0d9c158935b8ad2077a9acc36706d200d40fd53058bf24c129abc35f0d7a21229aacac3067a2c7222ac56f07261154253527d8c6e49f29a9c8fb083e2b329a8c6bd0dd94b4e00d91f325a54d3e32a865d0c094d3613e827f047a07c42bc5281813a4a029a5c6710232125a97ec1c7012e4bf42a4534982b21b4426f5347813e028400d5345869e46e29a1c68505d94d0627383b1080a427299fc1c7084a152299ec1190ce2125299dc7db0fd14ce62858898a66f0e747e748998686226299ac83f1082220c43286970e36185a423d32900351f7e2a482d90fbe211a8a3c073228d4cc6039808e94cf4cc45338a6493bb108c20589dca66710444ec522f83820504275922f0a894c8e17d932285b30bec08b867305b14cc653385ef17a54cbe09284a6a65b1aec8c3532b8ce21a4a991c11726454ca607680e90371279e27f850109ce279a993c5ef0bda26724f1c3ff085913e627f850109f2278a992c00f00c54c8e3a59265838a4992990c00f011d4c7e1b2814d03714c760a68332a53b012c94e529b85524a6a95dc24b0bfe4aea98dc607015e0ff2974c11b25d105ee0bd9108a63301cc125529786a24a5a920c6bf24814c5e0a691c2a62b18bc3325313828213c48c845d1837e1d1495545cf8b9e15942e852a1829a4a823eec23906651e8608d867503361f7416b412f8f4202f205ac13f06be06fc0b287990f2a1e2c3b180b5025d4c069808153055d4c4601481eaa61f10bc975c60725d54c360258136a603450498082b0a6171784126530981ea06f40b453078d761bb2982c28b0c35491e923816ea6070ad4894863909bd4c0631b84dea5ff047417252fd87c2) (q (ReplayFast.packedGroup 6 0x3612a29c489287d4b7e2ca8029041e07a26c2cd8523ea326a1d9c3a9076535be1d4839b074a35cca198c0e898714ec29e85950b26320c8fa8d6e887b4b7c1f0437d887a0df43ab44c1898613048a95451806a018aa27c53b0a7a327c8fa8d88a82f14ec29c9416a3ef47dc30d544d8c5e512e07182b4a893089c0ef54478dfe14826f0c319157536766ce8de0a88b188c8fc9126a88714dc29e842ca883118ca1fc5370a7612caa1ec1c50e961514a1dd1e50d2d50e608c81c50e8e484c2a254378606448aa1ac265236545fe01b917ea86714ec29e94088ec31d843fb5431890e50be29b85390a4150b629c853d00fe178c1e445258dfe1492a15c62f056950a624387029b3b50841e78d9c813710744c840998132026c3ab54278a7614e4a0654258a6e14ec25c51f9a3f2193293dc09d24f5508e17582b0a84314e429e916ca83f0d4c383541da3ee1872a0dc0b30865506613481e8a82f039423054158d1212d2a09c0e30215504631691cca81f039422d540d86de45da9c6c5bf271a014aa05c6890971502601b8390a80f1d1c37853338da20564199523589fe1a4c8f2854493bb010491a49d193ba4ccc4e8539d842a4e72a02c02f03d1500e9a484df029e0d62a00c8210f9d4ffe36284daa7fb1a0c2bc53fb8bc60f1a9fcc54b08594fde290814f0a554fd6290852b27e7053c27153f1897619ec25953ef8d1212ea9f6c4ad0a410e0e2c983a300560e0a9f5c2db04014fa62ca9310a7cf164c1d185c0a7cb0eac30685bea7c7124425953e185b60aca9efc5e917054f7603e807f06654f6e343932ea7b3003c1e247c9847e0554196429783d20a5c3e487aea7af04449eac015011d499e20b9266a7a70a9441a83430c994f1600a808ca77b0d941aa519d8d5e46729d6c5890c5a1aac33253ab84c631a29c9c0dd0c4e1112005c00b05494e3614581e8a6df1abc332535d8d5e198a9acc2a50fa31f443d2402d83a201a4016800c9bc70b541b38ab09b8f1d943fd4dbf8abe0a8a648c0210209317e9b78354849f4d6464881f703a20d941b383691b7e44b462f82af05624d7400a86210ae615a4127938d18ca371c66391a308da175c6b48cfd04d24e546a48227045230949c98de2a72b0da41628a6ea71b0d941b382b10ad2468c6df912d18be0d9c1b282b10ad215cc1b482af002a093c9ca93ab0e621ca438193ad271a32a29d6c2c903ee2b4c37093ad04d2334a9d6c2c906d229ba9d5c1f70e621ca41b48c3123461c0c6218c35058e4eaa9cac36506ce0abc15885690ae60da400a824f26ba317c8968dbf03ee1cc43949395187e30c48d182290e06310c61a8c5b0dc209a43078aaca72b0d941b382af056215a42b98369002a093c310935d18be44b49ac9394a7571b841348a7ca72b468c23b81f703a21cc43948703271a349c65482270452175c5ff8d61272721dc2ca87a2a71b0b2c9bf4d7d825a4e3262fd12d1bce36fc62f8477272635141648d7ca72309846344d7d83ee0d941b38369056215cc6be8cc1272233da9c9c1f706ca0d9c158935d0ae6081411382291afa307c6ee8cf7198200a443b859504d21fc487c81e8a72309a4537538d875247729acc58706ca0d9c2c28c8d1bcd4816007808ca3db005404551bb86ca0d5c043835886270d9c35a8312a2eb0e9c1c2512d86ca0d9c64650d788de188c8964dbf86ca0d9c97b4d9f84d2288a14ac269052935f61b283692759353e2f491429a731a3c3254d31819649e2695c3e5085d0e7e2c9860d073e16fa685c053195b21642df4c7190a616fa628c2831535306e2c985be861b0a2c4b2429f8c5a47020fbc30d06ce0da414f81f6980706040474857960e0bec5a147a98d56171a2c7c48718e912168ba8374870b007c1ba917500a50a7e10f91ba83f71aac63a41f7861a4e441b3836926b24f540fd87a904a207dc6df820504362fec69593b31806164c0158d0303aa163c3ac838509220a7c2e9856d0ae61e9c10186250c4e00446a48d3908fa470214fd3911a562fec0158759070a12440ea801f06ce0da460d8d49053e019c0078757040603742b78d39090a036461f429f9a561d641c183db0f6e07541b28369049e215c1e28ca70f4e34c403691a5053e1d5a60dd3911a562fec0158759070a075400f8625183630fc3d38857092207545fd93911a5600ac00f836706d2019c0078015040615bc3ab80dd1a7211fc8e0458f90a6163a60dc62503aa036423b83750fe21d643d3875700ce215e1b28369049e34ac65383830bb20f6c1e28d308f7b17643de91a483ef0d9c1b481f724090ece10b801f0ff61fcc3b7875d00aa0bec8d841f7a7224d640fd8c030f524ecc0fb8bf704ca09845f593bd17fd07de3d493b327224d640fd8c0303ee342c1328261195a4ef46a741f78f524ecc102939126b207ec60193d50b2607dc665825106ca09941308d1f1a0e329430785d70b7e2b3c5948857067a31c20fbc01f27aa4e449ac81fb180608143d48c1b06ea118c015859303ae0754132826123da07dc05980530ece1dbc1d9885b0e7b199434491b083ef075400f93911806081460d837508c600ac2c993b31afa1a249b1889310a604b43ac8383070a0f6c24883b30cce07dc39e8067002a1d5c08791c101ba314239ec7290e621c1c1b3836921ae06c40d5801b0116060c8aa845901e1) (ReplayFast.packedGroup 6 0x4a8610793e8a4e30d3c95050ed838249c2422c1d3108912fe07984be992b14e4876443b88763252a34cf8d04d23d0aa33c35706ba053419a546589920f1aa31d263048d51860c28110a8bf442408845c98b121aac2e454558b32166c39f42d78ce60b5aa27c58b045d505e1a6941584724ccaa08c07300de09f29dfc54725f60f8a9dac015019a05fc045539b845644529b7c14f09bd4cbe2b8856b0b8d4b7601f839088ab004408f8454a55b176c1e4522f8b420e4a904c03b037124f620b841b083224f2900c1f305d547360e480a1037145de1488a389ccf11c423b8f049cc7399c731508d844e0192733c3a71ccd4226844839b073242ea844d099074a42320f4c59503d1399e1d4839d2111398e7338e770736398a733c3a50732399a833c22b22e1376693e82b49b7b14f405281b89b0b0dac2d491609abf11f49974d3f87ae0f3c8334d1b9a3634fc56380f512f534fe07e80f712cd346e4a289af01f6270a167c29d059d34362ff857899e3155c0ce81a109c21cb43d947778516025421487772309337604b84150bee0f8a66dc07d09a20f1a66ac07304993346392872d0e01331629c92dc9977139c8c24c9b838205a2647c1c102d5322e6d3942d1991320e31282a298ff0e6c9054c778c5e1982637d32b104e21fa5decbbd04420e6c2c0843b0b5a2a1ca20802106ea1fec3b78c6b0b1a301c0ef820518464ed46a34c6b8b1a4e625decbe9177931663a5922e977b10ec5de8c6b042e084c62c4c6b8876334410a8c0717f931666038bf4977b08841cd85810876130c2d68a87288200841ba87fb0fe61dbc3ae85bf073e183c6728cd1276a2fd45dcc03501960874030443b8b5a2a1c6628c8f193e31ac310843b0d124ab221dcc6f0b025104110839b190647746358c8f193e33142d68c5906ea1fcc3ae8c7f191614ec29c936318ee2ee421d8bbc98ef06cc39a86af18ee0bac1788b149907323c64f8cc5288208841cd85ad18b216041ba87f30eba06cc39a8c8323a61a24357936318ee0bac17b8ab29907323c64f8cc5288208841cd85ad18b216041ba87f30eba474c34486af26c60bf463b4c6ba88208841cd85ad18b216041ba87f118d6320c1e78c9a991f3314a208221073616b462c858106ea1fdc4288c7f191614dc29d8623191e1b54a0a8646991f331429b85390a7a148465d8c8e998b326c63f8c8b288208841cd85ad18b216041ba87f1198a323c2438c9f0c4631ac1e78c8298d7130ca168c6b14c6326a662c5390a7a32ee1e6916d190531fea2082210b5a160462c839b0a7614e41b7917718e614dc63f847d193e0b0c312940b240131fe29d853906de45dc6398537096250448e68689193e1884161920098df14ec29c80db01b2322ca068c7298c7089c0314c5980422a1a5ebc23926892f562c6936e97a700749da42218b022f5429e853b17ae47d4a1f846304422f4c43b87f30eba0ea4261939d18dd2f5ea1f846304422f4c43b87f30eba0ea42618bd5273a336a5eac53b0a7a36125e8c0e302210886a198c7f0442159410e81de84431c9c39a85ad22fe31fc5eb8bd504422f445438c07289e1adc625c2c9277d3066237864a97af45fc63f803503661cd414d8bd705d208741004bd7a2fe2f5a110d17f0441301e10e92168987130ca2a4bd58a7614f45ea4be98d5e50925ebcc7f044e514216cc02106ea1fc43e680d905460b648ee422198fe088401a93ea97ab34348fa8c7297a714ec29e8c0723ea2fa2261c5390a7a0f3c8b684c297a314ec29e8d2f23ea31da5e7d0f90ecd2aae01485c10f5607a2554c1d304a609a44224aa78ede200a544c2db05612a1e25f8c63097e14f429c916d079e312a25fc4bf030614dc29c8523091212fa533c1850225298e0e9857d273512fe3978727097e1c04a1a8706897f31646ce87390e5e06dc29b81ad0a7212fc5318a671556098413e833315522f3c2c6944d27322a9c6e98c9b19f6359c6628d2104d20c6454384e915112a9e0d6872f066606dc39c827d154e33c468d8d5f1976323c545c60f063209a45454aa7836e1ce413e85370a721b9466a8c7b154e32aa555d1b317a12a9e134860f154e13a45554a638e6a1c9c5318bd30d6e122ca1f4a63a366298c5e84bd384ca2aa49048bce97a32aa45e7cdeb1bb21b946b54aad84c209f2554caa90dbe1b8c5338d669553374c3708d5f14cf0994531c18106b91ef61598334897f31646ce8a6314ce1ef425f8dd30c1e2dca3dec53916d112fe53382510a7614e4554860f28aa099413094211ace33146d184bf03a60dbc8bb94171a42188418c85810f792aa629b8aa894cf14e429e8cfb19e20f448b68cdc94c71c9c6ce85370e6a14e48d98a630d6e299c5568d0119a21a3c5e88bd4955b2ab43078deb1a8e1a3c5ba4aad94ce14dc29c8bcf1553139c5e94a679ba633c46ec8d3f0c1e1a3c5eb4a63a3661ce40db910703c2076413f857b0ace15a41028227282e298c6e98cf11bb2323c60c8dbd0c1e00a41d4846b14d22ab4141838494c706dc39c827f0a6e14e429e83c128be298c25f84e714cd12fe6d184bf1b89298e5318bcf050a2aa2a2fccdd07a233ea62ccc5918c614e429e916d07a2312a5e8c4e717a14d6606e862726b151762409410a8b71b7c32354598c862f0a14bc269052d515e00a8110a8ab14ec29e85950b26)))) (q (q (ReplayFast.packedGroup 6 0x162c39987250d6e3c5a3dec01500e21ef2450c2730e5a1ce4392873306ae0d740a6817d1d3e2282a3ec1810216005404447af8f5e3c5a7a8c35706ba02047a84f798ad6159c39c93dd01463354039808f1ea305f498f90ef061d1ebe34581d905de163419b85670aca1cb439283090f5e18245558f4f0e0213940c38a2d146a25844d3811701ea06f49234f4f8ad2159c39d872d06ae0d740a6817d1b7a02041258e9f9e5e0cd2555ca23051623b23d7c58d0d16076410d87af15564f7403991390b1a33445244aab8e5a1c94524870114a7061c04847af8af616340ec82050436089c34482670f5e181c2c5856b0ad2159c2b2873b0e5a1ce436a835706ba06040c3814d02fa2aac051808101a206e4a3a90f109c2294c709d32908c1294e2478e9f0c8a296c7098a529d3f28bc28284771e0d384e27983b121512aae30a8aab095e12ac219838f1e8a39e47319177179d2aae516864514791ebe7a88e8b0b2a0ea455546dd842a384a345c7af0d163a7c36e825504b21c942b3872d0e6616342c587030d6e41f47bb8073049609cc7bc82590c260a442f58f4f20de247c065944e8dbb1b74345543ba8761522a3dca47145a0c044b046dd8e4a1cb42c686dc9d3f163474f49a981f626a2a3cc487097551de35784baa8d719cc34b545b806e46f289ac28d141d3d3e2f5828f14253a7e2c58f4f04b209547bb8e9f1f2b0f548374f4f8e5a1c9436ec7030db93d063708a489d3f159c74f8cd49bb73d3c1048e888dbb291436cc5e914911a2e3d78f410b1a44d4392872d0e0615ac39d87390b16432482c82c70d1628b4a358ad304a60a44142834106963e4c47d8f95157626bc0398273039209d40a6944f03720cc407390e68d17416439987250d6e43246ed8ddf0e5a1c0c2b385f328ee094c7c9807328b6092c7a68607040e28145098a11141e1b7436c868b0e3e101c85e5477a0b21ccc39286b7148e27b41818960a26b1ebc7a0913503b121ae441886aa7bb028c13c51358e5a1c9438185670b16089c864913504a651ac7c9829100e63354125827528ee2b4c48f834527ba273aa3bc34b068e26bc9ee88faa26b162c2b49134a7bb072474f80d0a26b292451682cb058219047859027148e0c2487450fb908242f64328616a02f1ad42e74f418b1641ea3d7c58d1e821ebc3dd872d0e4a1c0c2d687330e4a1adc307901720c72dc456783011301405e2d687330e4a1adc12c860f1ef240e2805c5ef16013de65b98b710c822b3a7a0c58d1e821ebc2d687330e4a1adc39687031ef251ac805834716ea16cc5a2500b95a216cc5614f9594de0d1c54f4f798b5a1ccc39286b70ad615a4396907f206e1a3c1098a1115a20af4164900b1dbe038ca2582b32402006c0aa833304863d965b88f4b850a2a727a0c7af0e4a16b4399858d0d6e291478bca470b6628e274bca2d114b28dc19e8a488f5f1ebc0ec87bb0ace1cb410d8227114a3a7c74b8073011a023c1258c718146072406848a584aa09642b383d51e8222941e78cd51ee11eee3078a448f5f16343d781d90e5a1c9438182ef0436089c6388e9f040a1cb43dd946b0c2a0a441428e79179e3d123ddc2050ace442c3dd8e5e98e3089c10d820505de159c7a58f4118e2094ca358291050a335478b8bcf1c4931c610285670af6442c72f8cd520c616547bc826918e244d27a5c227040a0bbc2b3861528d6442c72f8cd5016e3de41348bce9e8333547c747af8f5e0762721c07301192aa60c193d694d3003c02f47af840a1cb42c6821b044e1ebc522861514d22aa47218e9f8ad2159c39687391d2e01cc125808f011a09d40a680cd28ed390e2b38e790f771eec74b4aa98ad228b47a08aa91d160b041658e43289637fa452c5670aca0f9c8db8609114a0f12554c5690ace3354a3a8f4b15523e5416082cb1eca512c74f4aa984d22aa487d92de9e9742b416082cb202e512c7794f41a17a0b04165901f28963be2534c72d0ad2159c39c8f451ea229a49ee8f41079a3d2c74b80730496023c13a814d02fe51de198931f28db0b74797c0e705653a5e199931d02aa023a534ca2d05820b2c797944b1d2d1ebe39687250b1a1c0c113820505de15ec885907f1cbe0ea401487af20e2185405b8a6928da0e123d7c5670f5e3de43ddc0730496023413380b3179d1ebe1349135179e1ebc05987bb108a023403a906a98e32f3c87c829118e12f3e00f83a900524b7c5e78052a7bb1cb41f393dd078951d61f3915aa8e7284c1a389f4a8e30464932506387520e6c8318e5ea8df00dc1c9546d8c8a28c2152c62501b20a92a35cb73068e2b3a89ad2df03d2397c0179063a0c60fac89a545b8ace1594a2d4c8381b2320a9c6c0290fe21fec3f990f90ede1d749c6545b84e607fc007824aa88b15a42b282db27d6004415b4f8fa88a09641298f8ea88b41c412a8f72a7d311bca224d7d8b0235f29a6c60526991e8629987a0a527071494952f181564bc2939c28b24e5497e0e1925e913b15dc44e4d398afe34e29f2c58328b54e762be93e4a1af0b2c86b532d8afa4e7297ec4e92659104e20992fca53700f494d529d83864a722e8c4210ba11c461a08710a5c7142497146eb867a1baa3bbc1c70eed31fe2c08c7e873f15f41cf5283813a4a0a92ec14524b9489e20692268b9308942e45201824248026afc6871abd) (ReplayFast.packedGroup 6 0x516203dc1a900f609e2035ce6b07363a22023c6410e86025c29a81c30d26222443f878f102a066c9ab8849026604dc1f080d700d61aec07a80f9008e051c3af4789807e12841ca44ef8fae213a190c321056906ee0dd87890d16162c2c686110ad2159c2b2872d0f1a1ebc0e694ad0c1251d48d780c511424f747bc882922ea335403984ad095e023ca40854b06a2138422c88e9171a13bc4ce89950a0a1f52277c4ef18b22f0c5d28bb70bde0de48494c5981f639f477283a31e092e365808aeb15ea2be457885ef06f210e484748e993162b7c5c18b8d173a2e5407d85ef08723c023c6c58b11d2314410d860716821e34a4e47d58c8a42fa277cb5716ce13bc5b9478d8b1a159439687251052072c1ae854f0e010b364a7899d25c626520ddc68b0b1a162c3c4861103b2086c3c687d50802421c5678b6b18b20bbc18781bb0ace159430480a50b1a15ac39d872d0e721c9498c91751ea206e438082dd030e52420ddc3370e5a1c9439981bb033e0724176835d05360b343804c598ace159430480a505de0cdc2b4872d0e4a0c2462c9487263245d47a792c9866a317a62cc1bb039226044e580f50a0252ac2a147d58d1618442c6858b0f12076410d878d05de0cdc2b385650e5a1c9496486092632029406881bb033a07241ae83550e020cd414d8acf0faa2dac166c4e516e2272c1668c590a262d9a3eac56906124f5415942cd9396346c0b782cd0faa1e62964d3dd294a4cc23c6c78d0866181c62851bf838a46fa628cc511235493608b92c8a37f19cc08b874b293520a6414943a8f1b1e3448d85f305062dc45a08b6b15361d2c73184250c0e4cfc1bb8b4d1076025c8df478d85de0c2448d828316822dac4c08b0f1536071c212804b253a181c3c68b4d23e343cc9265135941e0a0454d48e9a26a47c4474549b8a9220fc3c587db1106526aa1dc6070e761ce41cb9173001e50eaa4dc2d702660b0c3495133a952529a843c607085920a6303873b0e721284917800f015644ca3c4c7890d1618440ec82850522162c2c685670aca1cb439288291ef218247a58a6f151e16cca4d8a9f0e021394a569087153152b621587aea10f16cc3a485f30846150442088650bda185a7bcc21b1ef120a6396872511f623e448e890f0c0e16cca4d891f0e0220a428e80909053243c48e8911081a16cc21985ed21711e26345861103b2086c14282910b16163417783370aca0c24414878912ca25dc9ee94ad095e0dc44bd47898aca1a2c19b861105220a14414828f0ad2159c39d872d0e7252bc3d781cd095a12bc215854b071e1824062948128ea45d49ee84e1037208c422c81152966421c07d8e93296a1e2409a8bcf296f399c78654b58f7e1f4c12e82d10c1e399a843cb39168e2d445a98379076217b484354b3958652c61b88ac6a95f159c2b294af0c1229bc5478a9914fe108c3a681c5022e152441f878b026603d44d5818719a23d3aa57d3dd295b52941aa8243011d52ae41f883d0f16458c0998193022e05a44dd54a98c2a184c78554a79df2183c77b54a58146181ca51c1c9294310b4068482991f623e4487890911ae181c08b8911294212b42578915071e244c1bc86751cc603ec24b854b105233443e9891f0c8a0b42a50c90f1222103448c84330e9a07142a48e63107e0e3c3c584ab026603ec489549f81f6190c786860f1e1d52762178e62a93717ac32090c8a9331d0c3208692a92f19cc08b9152a92b1d2ca49c1c50a91524619a8354a91f013c4f6548d83da0bcc51a548993da28b417e89609b8f371c63f408982ea0222a3fc11724c950ee01f9133a4c644cc13c47fd8f621ff489d52478bd22942910c3eb00820e4a8bac07102ea023a402c3792442125c4138804900f201c2a447af839a159c2b2917d28fd02de05b917480f70c9403d92628db31d2ca1d4611948a491c3d7858d0d1652244b08a2d0602184c30886d8a91703d44d354898b16163439987250d6e291aa43c73b0e720acc158832101ce06e2519c5e91465491e34587af03b21844309858d248e28b417786d912c1491e1778a2d148e0c2492389608db30cdc39687250db20d744d38701037a03d4272816f0f32458c3ea883d05a2151c3218a430a3228f2a42c07304f1491e51a8117248d520e07a947da4261522923c3370e5a1c9436c835d134e1c040de80f509ca491a36cc18719a21b62813c379092d2aa64f6828914452896099819302c91ebe34587af0b16289482c858d219228b415e82c9204e3c2c071872d0e4a06041ae811109121c02512ca4528fa02cc2c581d9044e3a1c10d8f4d005208142c690c90ad6159c2bd85650e5a1ce439294831ef218240528f510e02061c51290b9074e0e14231847715523c2a512c3eb011e425c039839d1f2609a45125483816608142bd830929060e9c1c2846308ee3c2c0c08112a90702cc2b4857b0aca42e406680c5145a5204785847705860e14813839d0566425c00883eb0725520639d87390302443aa3ec58b0b1a51f285ed0bd110d51f6864872d0e4a51f45238a2d0c86190451e9481149151f65558607219251f47858477147a3a7c257892921715206380851f012151fe06880a50c111ebe3d78a4490b321640294f178a321c0274fc4af08651ebe3d78e9e91431cb439281ed04e62284380818706aa1ef40474e9f8b1a)) (q (ReplayFast.packedGroup 6 0x2adaa8bc5b31d0242461ce9090aa2b18bc8d0551380e201bc0dc403b80760e4a4afc07112bd54468e58202aa1f05c4047496b929a03f44b552bd833a4af2a86c5db22b5533ea678b4b08062cfaa85d4cf119154261a58ad28a8b1d0c27f8544a9f703d40de87430c8253eaa83c8a305d146d6320874b236948a62809228aa0b1d9443d53cd823219c45bdc30129c12cc63388119279a1a5a58cc40707624282277d3cf09522452167cb7b16622e7458c853506be1af4167874309dd26de55b89b716022bc43a181bd01ee18fca7d550381ea190409c444b8896129aa72c501111d204628a94e489270bec3ef4131881e070c02583790232495c408878b105604c42368492aa03102c1bc854925f6495aa7fc09d0816046aa7ec56f0ae61822a7dc1170ce65322a7bc6550e053de63a380f529ed1e4e7bc8792a5af06bc06851e582324b5a3efc1c5297247943a587dea17b1d2432085e9217a1a422bac5750c11464609f833b232152f6a5e81328edb014c3b687cea9f311fc78354ed9e1e183ca7654f78a06423aa7ac5dd263153ce8f28694a9e31cb43928702a11f06f42a2883f107a1e2c8b1908f026546d68da8544a9df3b2c2a58ec6a9db3c34a75c5990b8d34363018d0ca423484409854e99d9e183c76654e78692269aa72c44f26dd538e2a59132a9c303ec32194c8a907045c0e282f32905537e03d81e0a9bb07b4184929ca9b7113c26d53a183da0c24117532385e628b2962c045045d26969d08a468fbf1f7c99192c528d5257e0bb808e927f1afc0a284c48897112c25d470f886e123a34cc9a512be258c07e893e8d2b1a643878694a9b31bfc33154d7a8d227c2a30c0e309125182058c0b1037113be33984eea9ab1d2c3208541236b20fc41e888310c61a4c38a91b4a9a70d44381407780ee092a5cfcb9f170e190c5705299a4ba4a64941526b89c6069c253479f813a046e08d926a82d31e7c0b454d18c8a2b42a67c405082e2cdaa66c5050c8a1bc2935c3790cea49aa91fc47b09c540ee825839b2075485691f9214a9970d1407a850102d948e628b9238a9934f3434954c78a020a32a5cc74b0a91484e00a801101613db69098542851b03d4180874b297251f2141c0f51ed90a06141828d11da0a0447c428d91ce0a0e141828d050e288a141c9ed050627c2a62c3a91f19530e09282eca1db03d41a490ed0a0620fc41e878b22c604c40c98c9aa80f1404931c34501ea49840b7517b89c611ec2954f6d86923db2517d17b280d27863ea9262935327844d489b693c303d407b8af0935303ec4f049a5945e26a44d24a2f81ea03dc51751eba3d6151a4d6c9ad01ee2acaa60c74d28e14da60159369154e014a435c61710d61a623fec7fd223d52fe56a8ad713622b6c27680f707623bbaa5ec78f111251aaa40c423290149ae93583e2a97710e424a4787839236f209bc787026d52060e29480a973064c44754b5860227d2a57c86311011f7e0e287dea95b1d342a454ab8e9a1502a54c37116b1529e2b1864c9557143c27048858b662212554cc5115562912147c28f15522912a52c3451395527607a816ca93726041428964a92300ac42c8c1aa2cb459473c5487881a2d2a5b0cb610b662ceaa42c67305f61a5aa40c74d21f6152296bd2d70265516607581b8a8770294a1d511da23a04daa1dc07100ea36f43c483f8a80b1b943709056a07f0f3c81f43878b2e0e1a99fc15902a2117a971c137223a1a4a964c85321f2447a94ec12505d5299e2448a66910b1d2444251738022017a483c907081e2baa84bce87073a425a8b2c39d211544d60e3854921eb43d405c511f8b2e50127a8ce4b073a40ea190c0eb0641394682680cb1ca1062e83c854b20e105b60b6818b02dd063632087450f321e744418897236a1bc438a8f5082731a64444878f026b04e40c68134a11f064c0b45087895e044a7bcc7db05ad3db628190ed22ca05ba7a8c60f0d211bae3a386ea9e9f47d48b9827891430e4c05582788d17213c0208607245d1846782899c837712ec25c847b094d01ee0ec88a10376184403d868a96370a44489475f8522247203dc56b0ace15942c6858b043a2c6c02d80cb0186032403d86090ebe05d403883551e970544873475f8ad6159439d873903721d7c09290ef072a01d41fc475f8ace4c642b4872d0e4a3d3ca4392c880f7030c06480cb0e661c9435b856b0e761ce403d93dd037201cc8788725097212dc2ab875f18b3061c1ae4b1b843a314462c8e4304f127fe4a989ff05e627d24b9c97315a22adc17d896c92e72c6c18082f512e52c6e58d82f31335386682682551ed922860dd86110d163d442c588a098a33144148828511f1228639987250b1a1adca2785690ace22844ce93191c32418c1428f4b12ca0c045374f6fa1c24134307904a9e6b0c0c4c04e079e6a393c1058e069e6b08541048f349ea346bc3454e199e2e09547b783a91c313c5e82c83a91ca106ee5c681ba9e0b105c5b54f0196820a44487408980e2022273ec075011939ae01984a698b3029c0464b8d844e07624cecb41050a2a3a147d135050a0a3c4f8492b82b20cd2474c5ef1739213e02081fe90532d342058b6a8faf19cc88f929c8fab029ca4247af8b2a4b7c3d5c7ab0b7d1e363c6840312551e362078b4c8ebf1cb43928f16828f190499540f98c82) (q (ReplayFast.packedGroup 6 0x54da885c0f522154f361b89536a2171cb439294e30e0d2a8ea6f826529be03e42a291c702de54e4aa791ed0216540c18688fb1236238407a910b0a121ccca4c8913279a141c48a94ef024a075c3ef951f0c5e2a8aa4cc72d0e4a4f2e28c8706a217553418794e890ff4f2c5ab4509837a2382277c87f293105be07c830d0a8a471c0b78a25060254e48f6810b2a8e13bcaa580f50a1653ba277d1ed02160c3451283012a6e4e2c02584ef2216551c320954b01ea142c7008df3233a37ea277c04b0b6614220b7c0f90a8a471ca9c954f123e23ec320830d2a06246c470816f037a03d427754c795a60bd458954b98c5e121c33252358b66243a3efc72d0e4a09943814545aaaa03e418685450fbe289277cc33d16511f7e18095448a8b3be407c830d2aaa537c39994c7010a23ecaa785450fbe22740eb952e8fbf537c39680f92aaa553447d854506a607143a58725121219cc08b87df03ae538487087032a5e19544974ef981f20c34aaa82ef2a8a537caac808505de03e418681c52aaa434418788fb0a8a0d4c48d88f92aae43bca5c883f1076220c406873b0e5a1ce439287030e0e455431e817702fe147c0c189170d2a06e448992830c1e03ec48883ef1df115160e2874b1236247c32085450bd213fc91a883d0e2a556e43186e6aab30bbcaaa80f9061a5514a63c0f92aaa0c34a639557883a246aa63c8fb038a531c470555581f2471a87ad0f50a8d554e8f6810aaa6b2d0ca9a8976aaa303bc22f554f91f6247418088d6a26b0c0489a5543aa862c3aaa6c59929be075c2e3554b9396552614589aaaa8f2dcc1458a9eaa7b0a2ca9e4387805e0e1a3fec2690ff9551689a9536aa870a2c53f55418e8e4efaa9fc19d0aad540e3a4891aa4cf0e2c0214a25959e0a2c537450985161d244d58a9f2a0629ba0c6c1bd01ea28920b7c8e111f6244c68d891f037a14241a4818d02dd44d63a5804b084a499c0cb9134aa6f54dc5a0553d8bd22a7aa9dd53b122954e6a9c8918aa772a541458b5eaa7354e45b551c7923a471c5b8430d93020c3446b553985162a62a9bc28b151d54d61808ac2a4d71cb4399926a98370e6c60d553386762c72a98c73b0e72039ca2c552f8e5a1c941a987070e06147c332541f8e5a1c9428e941e9e9705547a54aa38e5a1c9438187070a321992403d0370c1e40d22b8c227043a0baa1d6c807075903e607c80cb0ae2030c06494df0106021c3999067044e0874132826121ce54bc0d3815105d62a8aa97c73b0e5a1ce40dc833321de2a8e8d48f6f29da40c47998f69206a09a41d28aa28ae30dac2b8486b8e9221aaa96cd1b226554a6838860f20dd548e2f492fcaa3717a48c355198a0226b273bce770c2a183c73c4e779cee184c743510ba2162b3a2b8c36d0ae2544605283f8a9db2b3c594833b139552fe3a58b6aa9530284021549f8b264cb24f2c50109ce2792910c1c1038a2512885cb730692272a4dbc58929d526b63a6908e89b716841c7444b8142048402142cf8aca546208dc00f03e643bc02140f9a9be1cec392844b039a03e496b92bd01a2155c0438dbd0142546c9178e6323f626fc5618b41226603d44bb40f989b6112c215951b0ae253f42a58401039a537c39d872d0e721c942f9873303ae021c04180c52346098487b8ab726521c1c92991a101f211842709333034e54b445180432a3e078c0f991a9059e2b444b38ac30236221455842cf859a0b3ca7482cb108f0afc80142cf96e6272c1a18b28859b40e476082c31ff903e6a6f844b085615c40e684db0e761ce4062932924a61c942a5872d03ae468c383808721ee020ca8d94fd095243c424c845f0372211ca91815903c607cc8d480f915a2259c56189b729d222144d640f9a952537c8d494fd0e4a1cb438391a103ae546c2f980f91a36527ca9440f9a21640d430780f9059a26a477582cf1e1a0e8c70044db89b6112c215857129be1ccc91084b7094e047c0919252a443112ca6f842b29fa152c0e692210e761cb439c87250e0e46842478087018a443a910c26529bd136e225842b2a3653f42a594df0e5a1c942d0922f071e4884304915d002212a4117856709b6468c5ea810f010e1c0ca888d1b2a5252fca4f94a8a97f52c4a5f549fa93e19041a494ed1395527e5ad949f16e554a64b3894506922612a88cd1b1daa0f3476d4b6d837a07144e44af596da2b34180897e8897537c04184b90e66075ca7595110c0617fca9792d708960dac1c58d0d2a5208bc44e8af4aa53075ca94830ea9ef1cb439294f6aa5f029406683eb2a4608bc2258123024a2bd2225c73308955446a6f81d7234653ac1308083097612e4396873329fa15c42168ab721e24af4199952d094e113445192532a3e48048d494cf2a2154b6399922f0082004411782b52a3d112e253844b06de343244ed201113954a6a94951eaa5722fc20188c0aa5315e41559252a5af067c96b55279dda0f3c77c5525a05e0f3c81b5523861e086c0928846aa4325fc0de89c8aa3f0c3ca8ec21b05d915d60718574a95352a45a1411b95be29ec575809d02352d8634a932b16c22d7aa8dc73b0e5a1ce4392945529d654662b386088aeb15d49a35511a07e4132423c73b0e721ccc02184a706de211a2bac577056515c62b8857495eb1cec39687390e4a544255bc5db0789046e5758af50236) (ReplayFast.packedGroup 6 0x14cc06d8440abd300ac1c055e787aa37a23c9c62705450ece2ca80290fe20ecc87c93108be31d342a3426f8dc2160c2f840d7813a09ba06ac0d701aa03643c955e58ca2195c686543786ce19f439f404983860124a1b53fb80fe4feaaefc0412bbd578e33d86b6a19b4334101495191ca012c4a855e192d2012447e55df8b520e4a026c04f009a2352527c641149d4c2e193930a973f49f41584b85973e534456b864117093bce78383cd1de5534631f94d0abbb18d4318873eabb719fc39f8635094d1eae2ca87aaabb308a488a45cd8d6a1732aebc62b0c521cfaaeac58d0ccd574e3638334a393453c36785e306652b9604e91c895c714ec29c853d15ca2b9c21c8ae28d2f187438d8696aba319e433b8578a5cf10d497355cf8bee105430d5223835e0ff28a8d22322a14c360e1930c80b31d3402c55cd8e9e1c0202cc1c70852152202bc0590002015a8fcc587106a18948fc49f193e2283a43fc87f1225572e1c784db2b93169439f55c7a8aa171aae2d3551689570ea9b890eab83289447d49f193e20a2c47355bf93ba09fc30384daab7b006c8f9803504fd241e48395bd11fa103447f55bd884e105456a4907920e2b7a3e2c33d164118763a4861c84df17ec94087c504dd52bea5786e89dc73b8c77b55bb8e660baaadcc62d08b156de7f084731d5556d62b785c6a2ef5554780c59d0b8d23be78088ef22ee2932871ca3d21c62b1a58dca3d16362d5a3afca470ebe2dc2ad9ca392b632b0c1a38b44ab5f2b3c14888faab5b15bc01d54aba9563fd423b8eae80c30184018803707f956ae1d48e34ab533fa42368eaeab4f177c1e055a58cb2568e28f8708aa071d242119502ab433ecc1eb8fb6ab3f433c7df4bbda4f64a043e2c8150f89041e5de8d9c8203041c0018100ab3b16742e5559b8446405aaccc02b0c1e15f410a85930746342aacbc19507c156562cc87a89dc70e6c771559393822c7c1a18b4eab23268450983431401563e3a6874716e5559eab38a0cab1b3fc41cd8fccaa4316dc30c503ba07654841cc903ca1af160c86b529b81ce4a6a2e8c28b0ba11c461428710aadf060cab7555f8ea2557a284c1c30a1152fe3a494be95571b1455554dd8cfa537292bc5fb24ad115633f845490231b2440852398d8a48e294ec6872539213e2d4884ea8eb176ca3a531786a24c5a260c531098110f629a843ca35b109c8d652ab88424aaaac5cfb507363eaa735c0371cd55076065958a8d175074a5645a38b461a2aac5d23b011d56260e68556a423071490855878022018aac2c5db0781560e01b922e8c131664304558194062d041448a8e977f10645df557f87320e94830556d80fa13540ad54e9883a47da860d0c108da3c328ffc587004211dc8ff864ea3b355b4a7491d8a95711cc2388eb4a3ef1d348fb94aaa9331d34a4c50fb8e9a43ec2a3557d9c523ed41078f1aaaf71664abcc58b0b953db60e28f6caaef3ed41d48e28a1330ea41ce9098aaeb09a45e74ec99da211ac764557381b611b48ee4e739cda0f2c1ea8e72aae33fec23b8eb2979f083c5e7505388ee11b48294e7f9cfe37e42358e009cff11dc2368e7eaadf120c907556d88ee4762ab5c6230c995556aaa83a7073238b2aaad5551c6155a61448964aacf2dac1448a98915b22b4465828911615596ab28e3107523f8aab2c3a5074e38daab1d2d7257a03446de803aa66f4cdc71b839b1c594cde1d49336aac317fc8a795109c97392c1d4904aaabf14642ab555d874e37f2a62d4c51c460e9471054c5874e5312aacd5591cba0e9472c555987520e9c837515d87e24572aabc02108ee4462aa8c6392aa154f6a9e89c8a6b3074c18c9358aaab0e747e5554d8382219aaa5cfd1073a38e2aa2d545074a0e647e755459f960e6c7f149a5934a2582a0ec74d28393c167829543883a106459f553d964e0cfc521552f880e4a0aa90c3a52075219e3a68866a4434884a90551fa652116a433c41d0bda219aa81d4ad0b66507230ec5b30c393bf62358efca90f26a44c04c9b828213ac64d48299052108ca4354ef894e12e2a74c46b1d59538e3a68866a93347dc2a14f059e0a2d029e6c4bb089a12e2995c239029a0d3419941698d7a04fc0b444c58d76050427b84c482d305a4376523581ca18ea227c44f0a5548a61a99154a23b176c1f383c085af551c1a4954a83270b5c0c9831aa217144c3804b61838e48a2552c91f069223ea023c3010ce204640234aa391464f6a443c02f03d521ae08c911d2655201602584270b6619c408c88048f3317a49a84775aa8624222a2c33b067a273a0b7cd3f206d059604b8095154903e62858b6e817302e407c841b2a6d03e607c891b01f202e420c890e8173151407c94df02ca54e4a0f80f9061a05bc2a295390f3228948e395471536025432087430602070ca9b804b06e202e45ab87750952220c5b0479981f20c348e3816f144a0c042f9953d2a8e190443585b32a6d05be07c954f1236471c48f88fb2a0617cc91a86410d2a221c43285e90c2d059607c830d29be471c0b78aa3144a0c040e187992a9603d48858337069e0594594510b81f215140b78aa30f3254e439687250e0e14649e68b568f33537c07c954d0a8a471c0b791ed02160c345518a250602070ca9c828b2a9603d48858337069e2a140b2c13f02ca1e643c581350096))))) (q (q (q (ReplayFast.packedGroup 6 0xfd449d419988c612ea086c10d037624ec0cc869d05f614b41e9867f0e7e133cafe42fb877e0db41e983d505f506662318199097519fe1ea8bdc85f7374426490f116f1066625684630376198c08684ad0802143c49b85572b12067488b849907fa19fc48784211681064633181ba821b24ec1b682fb080206ec298852f021a12641fe8d0d0b1205cc5c984ad032104362988935143604340c8cb97131206640c847138b12197a0ccc30115b506462988b97037618f438e871903220664389840129921a4c07b888113aa218c0e5923b0aae2e6427283d50dcd043649a84010cfe0ff41c4810c8cff06ec1f889b702e70e94b08410d874a10041fe849f1436118c17d8935037614b458b873f171e3704236846518ba373c2a7867f221205cc0864b8f8bbe0db42c48578962f2f6c555c5890b8d286e23184bb126b14c429784ad14350bee17d8573229d0bee0dd862f0e3a14c40c881990e2614bc20087b3126a2e4c2568989172e0beca708ada85f70bbc17d912b162d24d60dd85692b2a0e9449a493b87aa5802490d3df170d054e0a9801a8faf06a41f984e28bb30bec3eb441b883617645ca441b8836106449d45d9884224820ddc52f037617642988a1babb62e4a49cc3f707f21ccc499c1af094d24b60d484e2837724e40dd85d9125a24cc1b795f515565832499c5330a5e10043d983f7014a1264499841b171524b64968d652bcd265e0ac925492731764414492d8bb206ec29a85330a5e2e3c49c892d174e2e8c5d984490a264ffa496c92d0bb214bc5df84ab080257d40dd8939172206ec8ea95f50a5a1c94396873b2b8e24d249cc5d903764754afa85350a6214b4299852f08022f145d78bbb220a12ac5c98997179a448449c8a1b0f661c94396873b0172571c67a4b8f8bb2579c298852f125a2e3c5dd84ab179a190457b49398a5e14c429a8baf014a24e40259222971f176449695e70a6a14bc5c78ba309562ec43208ae8971f1004afa81bb125a2e3c5c8c3f706d658525c7d5f5037624b48ea852d0e4a1cb439d8b8f0956571c6cd83cf1bbd2e3e2ec945a9557114c686492d8a6614bc2ec8b8b0a6614bc5e445d98a662e9449684af0bb22eda49bc751155524d61e58d9a925b2e940dd85350a662ea42a6960b0a1e143449a8ba1125a4ff41fd4935926a579c31f8936926b14d42998bab171e4ff420d83fb126924deaf385350a662e445d6841b27fa0fec49b4ba9974a14c42999609037610045d492db19e12ea65d48ba58bb22e92555c50f2a7e2aaa2ecc1bb2bce0f4c23583cb0bb158561fb87b309320e240d495fb09c52e962548ba5167157ee36486cd0af12e962548535168e06ec25484ad174a153420d93fd07f6244a9fed1d52bea14b4396873b2b8e57ea5d2c4a9095a2ce48ea95f50a6a100420c841b174a58549fe9589125d4ff6392892f0b8e02949fe41bb87a606ecafe561587a6373a5d4c5350a662ddc29985351751584e2988b52ac230e646bf5121809e4482b07c0a507f944861819120a357161c8d541bb837614c4299960d2c1e5822b06c5330a5e58325d4c4191751583e0dd84c90a1a579c2998d65176f2df420c8bb6926f24dc31f8934925b2df420d892cac1b2e2c5e4c4191791582e29885332c132e245e3c419178d576e20c8bcaa7fb16741fe53ef80fa0f1a911d12106022bda890c71d03220664389912096f31ccc1f884a68cff12841f981b8837706ec5bc914e83772de426484cf09a2488c1df81bb0a9e1534256867f23aa2f6c1b695f50a5a43c40dc83f307ea129caed93fc90470e9c60e467fabea14b41ea8bdd2b8d06ee1b68b792446208c25591d52bea1004afd85c729d619fc2ce81ba9047579c26488231acb11ac1ea8dc290470f542648dc32bce0f54aff88230f0a4fbc295815d030e060c6b28c6100420b2c89353efabfe206443a86230b0e1b549f78646970314bc5c0522396f2456a414c5350a5e20a233fc59b0cfd06ee91181ba8cff19fc2bc545b8a5e2efe5df8b8096f3582426483bd0ada0f54a2d482990522de2a2dd1d52bce14d42998ddf1b86161c23595ff10361ffca2d91ab0002007c1c08c2128de360aa2dc399074e360ca2d8c20ac1315b48ea95f507aa377cb0484ab0b8d5826afa91d51bbe15b4af396090a6214bc5dd852308ee060c6305609895a171a8eac3d5074a579c2bf91d508d646ac0108c6119f20f4c30a8dd109122e0a8ead1d52c030f2c6d051d587a60ebc6e18dd12c0213242b9848323aa31822ecc4770bb1208641088788bb3364c6c7956f18910eee29a853100da17641dd4d39859234e2b03c4991b1d580e0c09412abeb57d4afc55fd87aa3742afcc3d507a63742afad5fd2bce57e42b585670af614b4b03846b235657fc00f802110361ffc1bf83d5079631846c18bdd184236840c1960300ea456c00d80df2be9581e272856707aa0f2cb005605a3da04328eac47708f614c45bf448389064752b01c5350a66008c01b83811b0546ae2358375235657fab00cdd11b424e1c6e155ff8a6214cc311843eabfb162cafdc3d51bbd57e62b385650b160e9c1d28399183a35fca378789006e017c5ed83d30796373c6cd8cdb2bef03246de55f5a29e0fcc03a84d10372032404555f3830647eaaf8c075003557be03780750f650dfe29a853306fd57b68d595eb8a62) (ReplayFast.packedGroup 6 0xdac1b6836f03160d0c45d89970dd6230446585d1031e229a375c8c70a16005c45883db076243f441988132a564a0a0c5c8cb002e22c41b5836d0ba2229c0c588c1031f10aca88418b802e22c42fc87450a160db41b78535013a2234463899711761e6444b8891102a4d5c45c88cd117e489c25688c4802f22d4a61801706de0db40c58997118e22ac467834927be230444688ca8317530c00b88ab119e0d241ac818f002e530c46788ab27be2304465850b0bd2101c0c5418fa986005c45d88cf11564f7c464950b0dd5005ea6188ab27be23040c780170ea2006446383b109ea15dc28c8e6f91860dc445f457786d60db4ac490830196459473740198a1e50ea00bc0172986023c46494c3115614040e0818f003222ec9ef88c1080a150c41e9163107620bc92e88c72876144c2b5c8c3232222d200cc0a30aee00642b58239069e09e48f381df03da0acaa61c18f010e516e2b581e0a8b31ccc13d545782ba149a96dc74d028203d496d509d879e4272024c7490b6a0122a1dc36d06de4ffa938c5f729c522e61b5836f0ce619c445c93db1189455e1b590f5873a424a3bcd2ed118d063e46588a70ef20a4445793df118217dc20a809722ae23240e3874d2876063c46784ff2a82459487a418fa7be23041b78c9524e2231c45d84e7031d50ee00b808aa2cb0e7445f5157914e2304465841500260dac21788bf22ae233c2f4805f22c9455e00b923b01151de645393df11961de421788bf06e2455c4618749095e233291bc51125d9455e9ef88c1119617dc20a809722ae573c4388815246e0ec41e688c7228606fc45585112169455e1b691568ef3229c9ef88c1119610541b6843122b102ee438877901754d461a19350a7bf181c9ef53fd91761aec4cb88c6a7bf0dac1b680af07fd4eee0d3819f03114bb60a792eca19702bc865534ba856228c0759116a67718d422c5313883a17a4a4c467f8cfe09f2982c303130948be975922f04fd4be6aee845ea5d316943439380a5b7070427591eaa563162cace52a58e9e1adc32c84b2a50b169433d938095fb102c57e40b1aa2602c227dc64509f51f663ec8acea4ab254c14988d68fb323ec14989f489f713ec3ec52459352253c07e896ca4474a7c0e481b9010243ba8a8d2eb156e45428eac56727754546886827aa2432c3c4c082f3159d414e32886570af1408e4c2833d12e924765088b71052624727a3d2eb22193d161498a069d930d245964ebda19e54a26e9c72d04f5091e37f95d4846b092c12385e10661001e12a82690bae07a400382349b2b089c90b4935926a0c326b2c60f1e892efe549828916ad21b62b98bbe850f21b454d82871235353e052809f078933c6a08808e97cb0214a2b4bdd84c24c62005c319001608da09bc119026e4d2a5edc0a304fd016604b922725f601625e6c5b70e9a108c8a84bc988424c12080cf4702012f1e34394c2978b1324aa84bbf847a22525dbc33d053a4be499d92e897670874a284bb18bbe133c1e34baf87ca577a5d6d3fb23d20f0a5d5c07907d20f0a5d4c56f0ad2171a112c035044a018a5d3c75907052e960f6827e95472a8c8954ba394260a4c48f4ba1935e15144de4b9b84ca48aa5ccc29d1ff92e5e29d9284972b118c08994aa96ef1d146a7418f87621afc0a2925d16ee20cc0c7881307c12e46092868722560bb40f68314971f188c06d8be497133d4c7cb83191f512de60e6807507f61cec301943a818307240c440bb8176063c060499986c2045c3cb498f883a548a04dc09b1332101c4c7409b880a026a5bbc5472562131a5b0c41f16c11e663a2879896bb16041d4838483270cf40c94b498e9a4a9258bc4cb08b12bbe8298ec895b755449ed479381ba1e4a517c5c30b8a15e250ec5850b02161c8644a1b8bda17bc5e149fd8ada159c2e349d586ce0474a2c89b78cfa0ba24d1c36706d2287414e8a1e93130054085479f8bf61e7a49dc48f096524de6e99421079e365249ac2f30ee921f620e8a54905314ec29e8190904710742f847d98e8e28ba3ebc0db08de1c7631184448e331c6475f846b1d791c6623b846d204513be4ad89a301ea27f20c9c2f5053a19cc35e84ef0fb21f940c9467f909e02bcaef43f3829e072c2888188837713c4989924510f904ce07d81c5026505ce32d86530af104362988535021a05cc5a441918b3a0e3a0b9d5f90cfe04340dd85350a66064425686ab16ee05cca0483f2832319fc287850d0321055e287911682a7055c0a9467f821a20a2252c30129f5043608695f888371d4c3a88662821b06ec243810d03761a9c2a684ba877f03d4577410d8a5e0efc08681bb2bf2121c5df43bf837657e424383bf021a14cc5db43bfabf206ec243810d2c2612b4afc83bf03750fd60ac86d106610bee2368dc2821b0bec08685330a5e2d7217dc10d05f60fd408681bb08c6100429684b70d3a1aac0b983f3270215942b786030cce1b14287873f0346155a1fac53316750bee08685310a662e24298810d0a662f1a086c10d05f60294298841a87e70e9441142fb821a068423181bb08020bec2568557077f143c33142fb85f6100408683bf07e60fdc1de836d0d0606d429681bb2bae02940dd852f0af216240b9892308422e6a1f9c72b094a1f5a1dfc1b5035e14b4200873f077e0fcc49d43bf894e134c1fb42fb821a)) (q (ReplayFast.packedGroup 6 0x496600995d0a4ab004c92c52538026579291bc013254d3d2e0098f4a8297004c0a5411b8026046a686c0131a19489e009934ea43f004c96951f780264d1a8f9c0132699451e00991468c0b004c30251eb80264aa28dfc013257d46060099252912b004c44a470b80261c2a8b4c013230145860099168a27f004c89f50f180264582877c01321dd439e00990f08ef3004c873401b8026006a2bcc0130af11b9e27985f70bd21d1435d8779112e1b9a1b7c1ab06dd45963a29164918707044614b7988562de25e6c1c517990ece10683b2a2171b148854f7d8b125652626c1511ef92c5e31a8b16821b04346264ce3821a338a606c10d181936c60868db09b5f04346d74c85821a3212689c10d1a2534de0868d36996b043465a4db3821a36ca6c5c10d1b1536a60868da89b6f04346db4d71821a35c28d6c01323e546962a592b2a3230d84a4b4169868605a28c3c1c123d543b60e090ec851b0714146516585164aaa8abd5612c1d2276340889c9ef30d247bc4283837a0a0a8a1c3a326d11e861b087a0a1fb109492f4f4fa3d23d3a87dc301237d43663a39268a1a334fc7e350b1814a1eca854c4210bda450a466c74d1199420e3a892749ab304346ac50518e8e152281ecf9d06323d62813d5d306a92d8609f8b6096ef12bc18a470d88422dda378c6c50e091bbe378870d0ddd3f5e1bc880d104e0f8c38d90269e8f3d1c9ee4f7d854e0cd27a2c607156d39be24c89dc9ccb0cc419685e12631392634e86a70e7d2ede0c18b7f80ea022a14bc255052d2df6239846d20a119e633c85aa962b2dfc5978b8716fa2edc58a4c9b97920f4c1e58fd697933f541e68fe093e30d0c5694287850e27c25d2c4e309ba1b142954b4996ae3d144894b19a4aa260246cc421080e236249cc39d0736397232dc0130ca6196c9a648cf8b0e0dd2466c1c7085249ca465c46327c523262fd94fe918f39241cd8e4e918b0e741d4903c918713f48c848c18cfa15c245fc72d0e0922ee1d48f7c917319f417548b59fe60f3c7eb48b18e561c12457cd3f20d60f3483c45d98e921762456ce6507363a02455c751279522a607a8c9a914f0714a3e47a38b0231fc2c987a29123147c247488d868a5272443c2fd06062b42424c0a3174920ce2fd95008fdb0a4c8d64779902a1fb420383b12b2e487a2ecc5b30bb11baeaad883c8aef2d24438456b9f5a0f3c7db44ed885a10d4260c0a507fd111e25e852687bb17e4a4c436f835a1cfa1b6c67d05cd0dae0a6832c831f14cc298844683171edc8d240bb8b2e221a00cc6b7002f1cac3814013803223241ee88ab0382063c20088bf002e22c42808543107620341b788c72506230400980bb0315004e1b58013014a0db41ff85f31196006446483dd1156070445f8017119a540c05c88ac8177516c05d88cf098222ec1a7801306d6006446483dd115607040c784010a02150c41d880d002e22c41b788c725062304052836d07fe1cb486c84e98cb21c0a260c01911920f7445581c1031e1004280854306de231c45a8141107a458c19d930911510dbe00c88c907ba22ac0e0818f080214042a1883d22c602ec467836d06de265ca1d85130ad622ea205c5f9050a219a1eec18f0802006446480bb119e005c458836d2472231c46585f909ce0f7445785ed11190f760438012831f22fc00c88c9002602ec467836b06da5444460818f115648e446393410a3e062a0c7c019119222fc1b5801306da5444460840b002e22c405d88cf038214042a1883b101a4a0c463943b0a26062a00cc0bb119e004c00b88b106d6006491d80870196232c45788bf050a17b4aa540198176233c00c88c7115613d445f80bb119e004c0e6818f2abe39ba0c7c0bb119e006446380130ea210ac46083b106e215dc28c88c2802722fc009818b86e2230a009c3dd031e23240c588cb00260dac257805f119a4cbca8b88be87bb02ec467818f1192062ca1d88c7002e22c446585f9114e02541b1801306da13b446184af0952233499788bf1152017c46288b90e9216cc02581c302321304738418f8176233c0c5943b118e005c46588b1114e139c3bb418b9196229c00b88b109ca062c3bb88c8831702ec4678019118e005c86888cb1162229c04a84e50a3a146445588c3084206fc0a080bd0ee6458c0b380fd116902ee0c780bb1192062c45584e509d21de20c7c0bb1192005c458818f114e1ddc465418f831e062c45580870bde22ba0c7c8cb0176232441984e507ba1bac00b88b10bf21d1c297818f06c622a40e285f1230e20ec41e884910c622e437388b5119a191416582c7118650e425588c4911b0a148fb4833817623240c588ab002e22c497688c709d20f7404388af050a3fca375c36b06da1004208951111810f7600b88b10bf2229c86881c70852526205dc18b115602ec28d88c3246e231c1b5836d06de232c2f4854b1632230449c9511118a229c21c8421216102ee1ee88cb0bd210040c588ab246e231c279801711620db485483b1118210ac46588a721a222fc3a28bc922ae02ea1eec18b115648dc46384f303960dac1b685570e4a232c1fb85e92126230485a83dd2151063e1b6836f0d7a4ff20c5c8cb031623240e087470a16057436a801711620dac1b6836f0bf217a420e882321f620f443188bf26a222ec4cb85270736424a0c5c0171162) (q (ReplayFast.packedGroup 6 0x98498c872f8ace0782364d017150e367400693fd126e1cbc39385370a7214f401091af242e1c0c364846308f645b4293815d17f204143c087f710ee30f46114bf981b2036c68783cf1b891e8613081d88d934ff4a178936897f188c53142218ade19920d6c60f052d003600693fd126e061c9fe89370a6e14e40d684630a4506b63d086c9001a5274a1981ad097e1ce40db853b0a722fe4aec8b8d1b3a5384261822103c6074413f8c671a02333467d8bf50afe5034a1c887719d61fc406d86230f4e298c3ab85d31946019c1254c678d9257646ce84c3293a2e34a7081ad143a303c611922b187b0f3c6054c0f841631ea3d0c6c90f42525c6ce47a1a88616b426183770d920034a1981b70a6e069429e8bf9171a0344731892919ca303c3d08db497f3099400647a1a65a4b1c63f43b9805e074406d84c30a7214f463f87a30fe24e342e988190eae4bb403383b90792302a0edc25f063e51140ed414382861e823d2cdc7017506b6006943b0d91041e9fe8487126d003625f93fd126e0034083945d284e3492083c00d0d9212fc0d68d251a2a36542c68bf918ce36743d281069803183ca7647a5841e130c364949d097e30f400e858108da0ea443b938d199906b636493cb001a1b2429e81ad044e36540ef85671bd6456c6d341ad8e5e06b43d28333001a367426186c9293a30046648c2923b621dc94f8deb0fe2327c87c8a63041e4c4431082d30561300636493fd126e18bc2c68c0098f70ea49c6887698030ac40ef83092971003663d8a8705961e9465581d300191e963648739036e09840f081d90ace086c13f8bdc801b14e429d86c9293a322ca068c7b150e0b2c6ad80db0c4636742bf84c31a0a1e946848c01003a50e4006806d2842355a684c5390a761b24a4e8c8b281a31ec54382cb1ab611bc3118d9d044e077c2b287a322fe354a682c5d71acd322e25f8d09059630f263dc58b18cf4bbc364c4bf0d921cbc0d981ad0e6a34146338d4d18f634a41658c41150e162c0f0950105d630bc97b4c7ba3461b246a385670a7214f41e083cf1a65199e243866698cf1b2425f8d050c5e1cd40d9950b020e078c17582b10b1a0784a18872f035a30be1308332897f30bc15f86c9058212fc6458a8718824ff449b848d28f912fe6338c7b097d322e9fe8937150e1ab424391d2985f1b2461782c3191634a45f48d6a991730bc64586c905863534a18d3fd126e1bfca184c8b9916089c8d74c8b985e4ff449b919d1915348618680fb10fd322e6c48d9d05860a6c61491af040a086c64f8d01234615ec690860f07521ebc13483cf191550ee9fe919d126d30be6179433950e36262c591a298f74f2c6a64c2f8d9234a49e58a8697c7123495b46c9a866162ca7f86c9286606cc177873505d61aac87246c9a866162c61781e318f62f8c6c482bd058e468c177873503660bac833872f035a1b246844d8985de50cc2c58be318f61cd40d98c2f03c60bac833872f035a468c6b582b91a4a1b2607192f7066608fc00d88290d912f8ea19858b17c6077a61ccc29073a36225f1d43320ce0bbc61781e30e7206dc29b853b040a09fc41484b308c630e45f18c2929f636241ce897697c750cc83382c917c6311c2c3839d005254dc1c24c3998720b246804c7ba86631ce2c581e0985f50cc9fe893728760b2415e82c7185e5404639946118f530be2c594ff185d50eea19858b29fe327aa19cd9d097e2a1c16482c52866041c21d9441044235ac13281b30e6a0e6c63f87fb0ede50ec8e7857103b150ee17794fb287630a2a19d4330e6a0bbc39386b70366078c17590e4a8672a1c15d82c50b1a078c17793fd126e14dc29c848729b250cca238d08a8674ff449b84870b1a1cd40d982eb0e721cbc0d6862f2baa0ac437f833303c2077c1209053045e50cc33c54d9a7fa24dca6c86650c5e3422a85d3fd2a1624daa87c6ab2629542e243947c9d330b0c74c543b842e007402a8bd3287553ee6a694fb18cd54062c594ff843e077aa7dc12d18515386010801f17c502de10480b699cb14dc29e843319c92c361798b0ca993280c17e8976a987167c2e5549da79612fa080c0210201525e29b853b0d6a12e2687c53b0a72343ca068d90a3f30b0c8fc4c0f836e14dc0d2853d01a224a46074ce5925233926d3c3cf1b4d51f635591d2a8b72104879934ea87700a411048a78232229a690cd21058637aaa1cc029005608829fed42107ae0f346d153e38c0a4a0a9efc26302fa444a9e5c58b25dd002e31285830dc2175c32688750f6e1f340055369859204b45c7444381b611b4221535789fe13cc57b5341a1f21d7495082d326814d465e3830ea69f071c05e534d8a021dda9a3c4af021d4d069b585c08d9306cc0db804288af1b2422b936ea65f16243335209807e4822919c74d2465178e0ac86d126921174198407f80fe178c1255313878e177c3835307815a006a977c22903bd0006000800902054bb606d8444a5a7167c2ce804300354afe3628702a56726ac4dd89c10f3e2712955c0712a1d4aa63a285e9260d4a9e39987250d6d4a7e10d944503bd44f627f93128c3b070c025913d0c39488e2d095c88027004c91150538026414a941c01325dd21b6009886c945f004c5174173802605ca93ac0132be149ce00995fa82a7004c0a95269802656f292fc013253d) (ReplayFast.packedGroup 6 0x7842b3807b24623354a088bdb03de006c0a8821b03da028c1b4858b236656c436391c30e06039c3a7813d10ae2d040668f6e836b068c0da80d09b47368c6e583a91b6939265ff83a91ac13876abf906f07364172709cf4b066537ae84b83a9073639a26ecc01f0b02524245dcdd9117638726ecc39b073a388a6e5c3a920f5371e9e694ee90af215c4bb4dc5a4b21ada685c9391a1536e63d995df1cc536d612a8f769b5740bc1e590309b4f3ddc12a907a9b47397c12a8e1a9b3b01cc11a4d918cfa1ada6c6d1211aee0a4448482f311f535de46b8291130135ce03a83c5011e15b48b58d5a9adf149c2959273247d35ae5d285229acf0c047b24d5b83c607dc09e90ef0d75355e3a787029aa704b46a6c2c512cd351e00892689a7712ac4ee4d39835206840c44d338f1204f2697c72b0e421ada694c17f02ee04f21a5cb5b0696270a692c49923e90e8e1d194909a2b0b1c5614d0f806e577c9174d0ba0c20ea472a4d098156017a58dc48f1635341625083909a030b6c9c74cfb8052165468548e3884a2b3246fc7270119236e071801a91ab1b7c3728fc891a3236c46f88d501fa234246fc0f701f6237a46dc8db120203d44714ceba16642d43078fe099cb06a40d780f0999b50ac158811d0ac133260a984de995709042f249b982c61b944dc456191720bac2cd85c6888b15842e98445097a0f2257ec53b0565276e20689da95bb2b74655840d15f932ae56e8aeb08462ba2651c5df0791327e26b836e991749cc2704c879146187ca064add95be2b542088adc9907055463dc1510035319e2dd932098ab5514ac19564989f4564623c3d507963f6a620d5632aa930f618492cc98734cccaa84c29839214e25ccc2f317310186b078060925b0ef4366892d07fd308e121815524da09f2609c3e523e9302e01e803902792ff60d4916b21b617fc1fe4bf981de18e49f04bf584c246ca5f7c62308852fa694e845c90fb101c43e4bd98b0e482a41ac2c3190519fe23b88352332233a2d1c5a30cfe213a5cfc17102792e3e246937095db2bb423284711e052bb677e8f088fdb025c2fb87ec91d323a49238a4c91d317b44744ae3878a0f0c2ef84de95b3032406181050279197eada865e801b00349044a87801a488a4eac00d1c9125660068b9e816300340584957801a4be2009c00d0025255600692c0926f00348884829801a275239fc00d2a3d1ce60068dd88e6b0034ae34727801a544a38ec00d2bb91c2e00695d68d930034ae546bb801a4332325c00d286d16fe006945e8b7700348e6453d801a515229dc00d24f905ee006817a8a73003498f4537801a451a296c00d2651130e00691be8877003493f43c1801a459a1dcc00d23950dee006870a844b00348b441e9801a44920dcc00d221d06ce0069108834b003439f413d801a06e2094c00d2bba384a082c00d02e2443a06ac00d24120e4a006c00d07aa0f2ca108da2801b003408281291b39003609e853d0a7603540829409001a4ff449b85370a72510c6b98c4f2a1636e42c38477287e11ec6d5862301b612e4344864b10ea08ac40c8225264a110c38e8c8706f607443d383c3076a3632082d425020a1a249fe89370e4e14dc29d8735034a1adc259848908f607a40d99443189d06ce06a800d03661cd41e095570c460ee469d43c181aa06cc39a8d4d077347bca2882ea83d308ac06a41a585de1a2429b853b09661ad42318d9d150e130c2c0802106ea1fcc3ae85bb01aa011400685370a762b6456e94c112d104f69fe9453126d041e2c38e9881ab041406a8107287e2ff46a6800d27fa24dc39385370a761cd423d8489097234ec62086890d6e188c4149557073a34ba083d43f08c6041406a93fd126e1c9c39a81a508f61224a7094250d6e20a408382111a021a24006813d18aa311c311839d223104f634482110b0e4da46754107820a1cd406a8727284a1adc414943f0d1204f49fe89370912538423d810708c6003429d853d12b2255c4aa8c3906f2311c6bb8587171d06de2c391dc827b50fc9fe89370912538423d81a508c6041406a800d0a6e14ec09694fb150e31544148623027a311a0d2cc23079e5084605413d873a502c88c41378c4a0b5464191011a71041e08280d50e7206dc3938735026e1adc10f827f020d04de9fe8937287e11ec231810501aa00340d9873515a246a4175821f1b3a2a1c3478c291b96036c6be4107801a041c0db8537034a14f4a504107ab823392082c5370a76041c25940d5a7fa24dc082848727fa24dc082945d0d9208141148a87043610ec06a8d9d036e1ce413f800d0a7204dc609846d15c62bb453a826917de50b41d88c0a826f4ff449b945d0b02008426185390a7a303c2368bd50ae637141e083cf1b210416a1f86c9040a08a4543821b087603546ce85810042130c2318c0f18521b241148d9d0b02086c21d8205150e035401084c308c6303c17793fd126e11ec60981050253510c6b741058c46036c2c080210986303c006837507724774aab87f10ff620643c28443224e06f409b40d59b3a160401081d109860bbc00693fd126e14b45fa8bd928720ea45f48d0108ee233c1c287f10ff61fdc3f990f910321e143b788510eba07a495080550b8216fc2fc80950ce604ac09486890d1a03548e98757020a11ec09e8ceb22a655ac35d871c8f03)))) (q (q (ReplayFast.packedGroup 6 0x477634384b083fb078c0fe83b983ee0ee28edcbc7109e4f6a8e9d48f12c145fe8bf8976a39b054c26e51cba19a26ba19fc33f135d470e199815115fa0cba8e0c36721de006c09e80eb05d923260a993ee910f2d145a78b1316c6232454f43038566519a17fc88706060bfc4c1430395a20c0c4b351bf86ca04f2727d0530e05392e72583a7074a393a67dc20f19f546ee845839b2171466600e936889a301d426883c2a2ff0c0c5a1432186420bb28b5d17501a934160068d050279372e6e58e5ea2d34afc2955167875238e28accfc5075238aa8a9cfc51c56083c78e51479ea63edc12b8fa8a24b44ac8d4511397e20ea467951119fb60f347f9510f80f6328412b8cf6a2133efc1ea8fc6a2033f1c1e78fbca19b0d141a389cea17f456c6274cad995a015a844c3cf1f5903e607c89c8a0af4d4425c4d1181923442773c3a71cfd39a609f91869c331a0417642d18e160b42699c59f2af1113e22785269a23030c0d9877898a304a4247499d8b121bd439a492ba89e468a129c40308322d3203dc07b1b12094a365c6cb0d9e28ba251c72b217d01ee03d825103b10496534808c80f7128c092807b04a60944628805b0196030c4ce905712561d4c2579589030e48aca1a92a70d6e1ecc395867d1dce346c8fd9133224124ae82b807b094631444ce81250186032c064805b04a60944a1a92a703c234cc2b2892b2702583c81d9089057a0b24a678ee32c06060468881b89257578c3a7892a9acf14b4230492b86ba46ec308c08122c1128e12894df024a094c62880cb1256184491d93bd0945184682b8c51024a032c03d825304a2526c6998d671ede39a43088e18a17f17943405057824a09445c6502fa1de0c3a251c0cb019250743a8955f0e4e562425b84a31c49314603d8c509257049411380c30196032403d825304a2526c4ce81e1237634cc1ae83570aca359c040903b12564e027a5c0e715f924ae7a590e70279184603d86108da31b444954ee7a0763b9c69a83a51a813e4e2d585789e071c9c047433582a204f407383349cd34c642b391a2824f003c0934c5f968a2b0c3208b42850b3c0c57e425d8e16468212acdff0e4e056a092c25304a245d462f836700f62674628825104aa37fc090812521de01cc12e93a30729095662f83671f2601ec4ce8c5104a609447318d3303c215942b3956326320724a62835529360954ae99413050a090a62fc25304a245d412882531f2650d403d8c51133a317c0f08567263209742b2902f1cd1317e39483650e62317a817c7891bfd39a6129807b18a226747c9825103c2159c98c825d0ad215940da9563039239a27c9c07b133a314403d825304a246ec1ab835d03c205340e480810aca159c98c825d2ac60034062916107293c0e17182df045d0a1607a89cb050a26aa734c35527aa0accae94e258dee415a6ffc0cd018a04f2100c0390401351e0078d469b4712b46c6c00d072135de295852708f6265a03dc07b235e094a5cbc74f0c952d7e9ea810a96371a1c25c427184e20bb2586c477218d2bb62398aec91032bb423b90be8fa72b34586897e8d072e5c34185788ebf531c5ba44fb838a13ea349d3f1091e0c9e24d84b8864b0c9c1ab431f838a235a168c71d091d01ee128807b05a20944a6f827d014e094404642d1a9be48c212ec8bb04aa37aa126c2ad066a1b3c2bc4245886a398a121cf0b075237fa0bdc47d17a901ee129824d00f6468c128825306a239a203dc17b04a609441ab8327064a0c7c1228f0303c201ec94180110486017ca27424384a2078403d827f035e4a0c6bb95af0462094c19b82ef04860c3c3af8b9105da1d0c320866b0d2622043e982d101e603c421b86410e861a4c4448881105a1efc99e825d0bd62d7a121c25103c201ec712417b84a609441ab8245049a086c0f681ef04e23634121825106d2078400d858d04a605ec12893df030e14b45778b1a849b0944889824584a60944122824d06a233c673491a2849b09440f0825100f633c2122c2510146091410e8da303c10916051825304a20d740e48357048609141b494df286a061c0c0824d17b6086c0f7801b0a5a123c4ee8f93205e2bb473f812d15dd425e38e90618a5a470282bc6fd034940be59c8a1b1bd53e4e4bb93271bd53e3e239847720ad3dde2388eca9dcf2a1c1c94df59bea37f41ce8ee69beb0ea41cd8df48d031a1434085789ecb177c0d24f03923e0a445b94efda422524a74cc7530aad39a62b38cd48d531a7c35481a49c4b0da40ee4127802a049a6dac0f1235909361b4824d21ce0c9409e4da7861e077635186b3034901760ee807b250609fc008805c9b4701ec13f425384a2094c0ec4d33959e0a14537425995862c1c179897684a709446998aa904a207842b38d332632162c4ce82531b4e368c1d280cb1f1d094e12982591f260e941d48f8f01963892699c25103c201eca08808d04a2078403d941106d2162c2b3856517b648c4051821b043a07b40f78cd5003605446da8e692ab2342c0668d329cd309440f0856700f648c466a815101460da42c591b31cd23a64066813d01ce34bc1984e999d7a2d02734c857206e40d46dcc60f168136d612881e100f650445ed81ef003608746da825904a207842b3807b246233540a880a328220da42c58deb2b7e439c09e80cd039248ac6dc4db584a2) (ReplayFast.packedGroup 6 0x39ae29e85788b4b4a741c792dd0b4a0baa352d2770af1056e007815b18151a0634082e68c9f0f6ca0d4051803e0142324c01f004237c230cc64f0ab619222bbc5ed1f6d0bde2bb861885e30bc44b382f715611a6e352869b044a1c2c9974d678bf2538a6a3cad30bd62b3a66bc0a300ed2ff607382b495b3121c29544cd827a14b42664a578a4e359c2474927968a0d244df473b968616d45a044e9891256221a1c9c316b60d0c590406180c20e5226acb27067a2dba1ccc4070842249a0e0c153247d018e208927080c34654543405d80ca018ca2880cb006e13541b483670e521cec1b2873100c24e441cc805d2b02021c1328371177e2b6452b84ab095e533c27481c0873313541b38063006e01940658ce119ae2b64667839923dd2b669e184d580c600cc0328ad909a9295e2e782f92075275e9638fb49277464c16781dc89ab419c03280c900c60f0426a80cb1a8e1d4c2ab817709ca12bc09d8033006e514449d8bfd14ae40ec1b889d694af0194a28804505de0174a4b8a5697fb0194a28949b00b924ee03280c901961d4c2ab8063006e030c49d84d1189d295e9128a5724f924ee1fc960f0bfe336a26ad06709aa01945fe808700c600dc065945104c24834912958124fa559c20b8ee3051303d414444d580ca018c01b80cb09aa419caa244d5a8a2019406480630782351c01980cb264a49a46ca86a3189e50fc1e38cdb09aa39ac49d5269917247bc84a4d479a8e01945fe85cf00c600dc0659451062a49a417c903b29375604a4bc26127b949a603180650196173c01b932524d2560417f903a9a8f01942e78063006e032caa2917f062a42525fec0650192018c1e0803701964c946a3895f011e2ff464d549182a6138a4ebc2ef1172275a147c28f29be2f6a126c1510499523e3068eb2a8fb30d467e867f199551be7df8fe71f3a3d640058fe4a8bf05f40ba813ca8bb0d9c07392fe89471ccc25152078aca481aa2acea51f920b0c7cc53299d560b2c7f3522592a655a44c04a57a44a2efa202c40514ad039e0739328a58f18347db4aed9d4a3f2433f8f9891032bb444050c58e6e1ca435b4289851227d22f0c5e102e516e62dc90c49d5b11947564c9f993e4b1aa29c36721de331409e81490a4d511e86e862f237f03ac07391bf056126a67b283c692e33a8c7dc82c31f2d0bc617e82f112e126564d4899485132b3c1448a6ea88b1d3c35b49d3930e2b5c07a89d2a88753f43854f658bb63d92a1dd43b29550aae15582eca883537c918828e826b03d409a543f8bb6177c0ee543b899247628cdc6af2335351ea6f8d47051d50e6a648ac2a86f50249c0860321610bfe17f8953296a2842954c657044917862f085dd0d5127064e09281135516e62dc92a916e143169548a0e9ccf52dc733847321894e5e1f2939728dd50ce1fa93faa8632adc1e283c30d9a1aa293ed27d13951336266845e9e6b283c79a8b70a56715b42b385ca9ee744349184bbf977e281a02ec05d051d281675584751fcd27ce9fd83f5273d18ee31d8d0c93b73f2423b8ea4838356040e095911e6e41747b98a0504d20de44f941c183824acc81841c1aace0704ac049d7940e2c2417b897a93a327444eb89db13d150be751846d1f6149a6ac390ef28a256ec934517fa2fe280a954c5b70b66284293ec9a1051226aa8cccf9d1fce19fc75550cd8d0249527a7c84f0b523d3a6ecc39b1bb104de1648136816f00a405b45fb88de4662005c2c1001504c62fd813090cf01ec4334a338bda28ca14ac07b05293d2e866927c836306c47a54cf184c633c233fc0210cfd48b627992a8a3f301ecaa6486d8ace21b25fdc47723f1096e03d825a853301ec14c4207840e2fea721c2611c8524b62ff892c9847029c61150a9882a48b21dcc1e307710a4614890a8a66b1d2499a52e185224b82922c463248906ee19d81ba8f5f083c3d74bc188fa325a4f5cbc10a0a27aa9b4c4f91782277a81fd36907aa40fa9b4d04507964132824d04926d150b683984771dad491e3179246a84f04fc98453efa7de2dbaa12c97f159a0bf4506542185fa2612a00c121023a46029c9c3d71fc11e4e9c994010f25502e87782e8a7fb25dc07a89bea6b74d6ca255095a12a3eba824c3d320914fbe566834913914f7e5638b5b0692270a9eac21b1c314f361808b58a09341341eb9048a12b0f547db4e85a12a0e747425041879e4102617d2bd185d4ef681b83d520614e362cd859d097612e487384a7089a4b4a9b4d05507aa4122994c0eb0279081e0fb820d040e2fc25fdc1f7199e08245fd52b39e6e081c7df4e0782a237fa4f3c9e701f1221e81a8fa9042a391a14bc0290b2a0a5a419ce072af90706ac9888725660d0c3a381c1150a20cc591532793922b3419d8b269783141c2858bc088ab0abc22a82b0a63f1c2495f85228d231d0c3208690a5f349cc31d4ec986762c0a4f8c9f1157515162a28ec8a5df09848d395d4a1b313fc86c4b15962a2b5a8bdd17b0a4d4bb6873849900854b1e2968956a58313fc28089ce8dd71d1c3758546a53f1394a6d89e6a4ff18bcaea40cf819e031c09e46838d06069293ed4e7149149b6a9882aea48f18b4078523f80fa0f0a917cc0b12be45d43845223981607fa908c0810035482e27f8a4898530d746148356a41308140ec51f582461842813d02706b9)) (q (ReplayFast.packedGroup 6 0x547ea6f8aa906d206923d5ce931dfe1eaca8f44e789fe139a18fc1c7063d53869e2810e95fb538457e55c780f628f2860d0c1012156fe57184dcab7b11c42328feeab6347645635511ab62123a757ceaf1fe93c8e1078f2295f72beca8855bb85e62c4a9b4d2f92aa54d5e30a8972981f160460744e789ce2da257dd35709ce2bea63dce5d04123cea4f5c32d0f9231ea27cd36909f227aa97cc10906f5113e293844f25f13fa67f4846b1fe927a64f289e8a9b3272427389c6a65f271419d8b22927b0a9c49e52ef822654da581d023067a0bcc5815205a5de46ca14bc209052d319e6339204820b06ac0824c0f803e303a003c20b000d45ae35594d8914b4434997400b84ae002a2eed5bb114901de2ee8076999b16748b542858e460a12620c62f199906d60da8c4084ab033412a4d0981863422009c36700254a7e94f84f8a5df099497742978c1e0a5a4cec6fb1339197e2c4865e820b06740824c0f8b2a303a30ec4270c394c4e03a93129c9f1d3c7274c8b991615a48e24eaf9d5e19fc7d04339868a0ce44de55bb86720d1c59655b58212006aad8c1890292053c23054a5a94a2912479d4df04f62aa2478c2b3056203ac8dc433f95760cfc51646f18ea2143c378427580f628b203bc27500ed107e478841d083e23ca478c8f108422992ad7c1ed253956ae8d6860504f940f681e8fbeab3b0a2c485437b83c607dc1bd4ba7974e1fc2ab5ca6f2ad62b328dfc723237d3ae657a841f2a9d18fe31f891c9ca756acace4e4d9ca611ac72642cd9d720b32ad6cfa91f720b047cb55abab563ad41628fc8ab570b1c1648ea4ab4f471c180830cab3b3ea47dc82cb1d45565e07382aeab2b1ecc1fc86030729434ea08827d1a72022a746c20f1d1931be00a80f108a20f1a502ca051fc1200693b8801033a06a40aa82df0086470249ed0d30035125e338811918de125a491c93d12452e8e5d18b72a81f3fa4757846f1fe9322ea07814f1915564e0f7921ea0bf417c1cd90768f1b10643c64c9f893a126c64f432385be0c8c0d243fd81520ff2a70c365055d054e0a994e0ab2308ec8024d8d9b7a3632703c3651c0d561e3a89588ab07558c2a2557f937649444e240ad815a12e2a94c8a1271d38f61cd8e3c9d1354a41d283a71d11551eaa3891e914347a4450557dab7e02ac0578390855b22541569004aa7f3bdc1d48df6a76356ac7f84f499d0208247a448a1aa7e577c2b288a08903120464b52f3937e13d459e52dd89524bca936c17925b9278e06289e2a0e74ec44ac827724d940168d682789d773c847f1820f1c61385675d8ed720e60b0c80249258416085470a4923924a108420e89228a83516c2a04aa58a96220216bd5c105ae2a92abcc1cb031155065019541121d432e8f493fb219555b623995a8aad7359c5675569810a006aab1c10b2826038419655618216556eaa980df01c237faa21d4430cc9554674d8edd1be655d4747554d958e2c8419d89c299174714a07856f191555061498b40aa7f47a4aef88952b5a09e29ccd399246943ae10d90ea9d7754fc75d82cb204154fe15f82c11df554de9ef8545267e22029a8d35109694ca69948fbea8b3504c08580df05d938668ea8e19061d36d613c81a9035e36d2155d45905553dd67e18f399e72396c7ba957520ed48d613d889504f21ccc39691ad01c648d2a98d1ad04f954ae9bc810f21de038c17642ab912a09e40d782ab23592e8616e82df06560dbc09e49f186ca15164f88545174127c64f88ba0a60f17e442540a981524c1aa94d0bb075239eaa91c41d29d922fe39288be91631c8c458549d99b6527247ecadf084223f2a8fce7f1dfe4a847494343a6660d0aa8bd2f721d2544e31b931c865704f41958bfca7d743bc176523f893248fa99dc6c526750fbe15789590562039c1f794fca6df00449f55129a2524dba3e2c7c516b5135626a8acca67f4cccaa8832f065a18d499f5511a6ae2bfaa85c6c712b153feaa89333114553ee076956ca32b465415894fd12b1465619991c3035253f48ca51bf8e561ccc39b868298f346fc1594c39987231e2a77c5df22b5539e5378a9d06022592860c17911bd42660bf817701613bfe860847708d63bfa035d09900d5538693984e2a9b7395c1d4906885eb2b1c58482f516b13b865119257147527fe4ff90329d733b8416482bd1d713b8677082bb201953662459376a9930fb406a54c79c6a0e747e654c58042007c6f954c1a1e21c0a352c07b147110ee21d86a4a96f038c39c54b580f64cda9ecc38f072215b49ec48c7895a0e42462c8c5118d528603d896091c7238c47d549d87d204f2a39d47313d950161c484b2a0ab501482d86e320a9526e7e48fc70dbe3f0aa4bcf65229d02b609180aca8a3126426d5065a0ca0f3c838526789560b449794f8f84d21eba7bbc183011502b60569266954b2a9447048f5924e2b0a475cf8f1eee3b42469c8d311ea23c424988eaa87f513c0f046eb89fe1baa03cc079078d506e3638354a65f4c7499995a6a08b15a40f04eb785820b2c75b5041a08a0f5c82053258e5616aa96ec10902e2003400d5045a0aa0f3482252c7930a0d044ba46558caa19742bc5271810a4952934c36d05e148fe38e845893ff0f5c81b42f185e227fa0adc01102b548361e68fda8b4b577c2d2519581ce0aca64fcc9f0279) (q (ReplayFast.packedGroup 6 0xddc2088ac924a22ac2208d32f2afe4944764440581061c2428c82ef080a0c3c19186c723ce1c0c49e80ad815a10b2202c7090a3e144c28c8d57176226b41facdcb079e536a191c7090a3e144c06680c521de09540088f8b2381092e190821b040a0c8c95e824b0e1203041fa81e10ace13e21fad2bd01821c24059826125de1014226424b86464b5c190821b040a0fd420881e10af6159c27c80811a5231c41258d4f189e02cc03d95c70b76528451683711ce64cfc07d801f1d263bfc8998cfa89f308147a5852109f250b498c90cf17b64914a6f8ea4882302cc04382610a524ccc2a284051d4a576c23b8fc8880b02cc75e94872aa10fd619192d70642086c10294f117b60fd40f0857b0ace2f74202923b039a3c0a202d2bd237253c496b841102fe34a46de8d4f0f56438c62780b300f65284516840506e239cc07d801f22663a4467d8ef68f571484a16961501362b7407d8ea4882348ac85884f92a7a0ce4a76833f147654b4208932889f302cc290942d219e4914aa88ea487eb086c19094f106464b5c95e8205010e075c0418261268a13e40e687510a1e03446de87032036328c91f80a1118e0c3c16983f5189e53b4059954d1cee44cc7498eff08ee11b4aba8f9087eb02cc1fa91d92bb513e696b92bd0a462b84391874f061e0b4c17694ff174a13e4a76952d2876553227cc0b307ea50ecaed43f5aab23af450e87ab16ad0c8e190821b040a0314191870907ea07842b3856909f210ac8ad899501820fcc0a4814d08be22048718520932b1c247a588ae8a4302ccae395da89f307842b4856709f2030486d8149029e053422f89e126da16ec44090e321a113e6059808f1e9601cc27c8f7487eb1c2410d82050166021c13095371eea0fd4226d4ab2bb50fd6059955108e62ce45ad89951b961b7c307907c86470c8410d8323089a152c4af8dff03c215a406680c50a5614840ae808121ce43bc8308c7907ea27849b685bb23b2438c8ac8aec8b7702cc03d95c7294228b474b80fb2aa11136043937c8647152c191895f064237fc63a874f22d2020487384b28647152c043832115c21d3c63a432184ca468c2b2832106463d1c7c6848f25ae4af41ae8c2902ba16ec05291f7089a03bc1cb8e6311d21a94ae74f8d9e8e0c8c19092d72346159c1328c291a9e585464d4f4786460c848d1856904ca086c06280cd1f1a123c296835d18520d5c04090e721de118463c861f0da23d1c03f4f8d86460c848d185690aca099406680c506ba30a404090e720c22204ae3878922e90c8e190826518b10c868d185690ace1594132821b0646477c6688bdb17ba444424783212b0e4b5c95e848f18ce3e340ae817d06a248446de88a3089a0e5c73194cf0d4a46627c6c48f204e023c03a8c870932398c3528c9a86430314066832109561acc7c651118646468c2b3826522224b5c95e96152c2e05f40408dbd078a326ab0bc08f00ea326ab0ac07b294228b4ae380fb22662912190c30f2c2a069c19056159bfe0b748778081204d444619191a30ad2159c1329110ac232204ae39175a66e2ce2888c0cd018a45d46ff849d1102445c51e8b57229e01ec2f69110893b12748304323a34615a4132818724561bf437b808f22ea01ccb088355204e1ef41919613a9be313ab08c265011e01cc8ba91a30ad237fc1aa902705ba1ef2b06c6e311aa3fea7facff30dc23fd2449c01d1125582e2c1857d1ff126b65618b3f27fa25dc59e89bf168213ac4d6508f95862cfc4df93fd12ee563c84756098b2a07aab00cf651a9d45a62a58ae1a2d2148a42cc8590b812b7e35595f48e772b842f48ade8b731cec2dc8a02ab3f3af4acf55fd91d23f1aafdc7510e0557e65438394aa6754cc56155f597524ddaaf8c02900a1579e77f82151cfd506e10d826104f101f61f3807c89b30ffc03ec07d09b20dba746ceb11d1a37ba84dce8b073a426a34ac5b30d292b6e56d912a9e83342c99b806b1bd601ec7a042b1a08a0ac25c3c6f90de60dba5c1c04100352cbe03e83c495431c04a0d870894971aac2e744d989b20f1a388ca4b15422cbc5c18711170d08862b28220a37f46fc25350cbaafa432aa3ed11328f9575e043818728be30a439487310e0150a6161907c9f171c8c39594292521386e7c58e38835b575c0d6838516ba161483d41ad9c12397470d8e5f0b2a06b2af2c00b1c81577611789dd1a15576e7158f1d0052575aa99d533137d575e7158b5d1f89574e7fb8e8704123d32961c7292585472e75883a91bdd3d2e7a591ca890b0e9c1d28e4080a3014400f8484aba312bca6751cba39628b22d3c2e505d2169c90a4f8da21604a25d3d0bb1f1a42e480e800b20dd2e7651b833b134d2996391872b2522123438149d9974e21da3b0c5870ec10ce619c833e8f3f1e7c51f487d93b2142c5ce473b840a16e439d440590fa10145324f938e5a3e4a5e5c4f51795536629f850129b142de85b81c31231573e7fd8fa50cfe3aca078c1af01e202a278ccf191e523cac0058f109eb73f0c7fa8ff31f42002c7ad546f9fca3efc7ac825728dd35967a18d651e41572e1078ff8a64b098413d50b7863e25fa80dc703264a53027c5ce171c5638ec0058e269e9341b485b90b52036002c7c54e0f9e9208541058e0e9ddf0f5c1e78eeeab9301ec523550983da4baa8e5d5092395) (ReplayFast.packedGroup 6 0x123c062852c9b97127409e46798cf21d4428e818121064c4a5e5d5bd1fd119e633c8bcb06a61d4428e87090e0e122c458c2210b1a43c233cc51d0ea22f2c1a987071d02195c45892c3283e089491d84af0d564edc6e586791b0a485c0f881f5010e017c8208995266e096233cc4af276e155433c88c707da2552740c51d22922f2a6e5c3530ea21474a0f92c30e12122c3858bd49797372c7488e8124760204187836721de2f2a740d23b1b961d4428e84af0d5e060438287311d013a460c0851d0e12122ca7048b18d3a22c26e5d23b0a3a372c257818125863a06955810f29c2037c6ff4e099a5e1c026e5c1810ea21474384870723a24b0c24586c7296e12dc89591a9208136f62d293da9b4f1abc98a46d182b21b4494d813c97432e8463c4d9d8ad215949b793e09acb45049a493009a8f1c2498595cc99c3050490e4cd583c607dc9544ca3876242a2099c11705e604ca643c119261931ee04a85f90516187263ac42b2c1d2c4604b8b111fae1dc2638c3791d4d314602d805c987301740684be9830655825e5c0c5020a37fa5d2c4af08592e76173862f0af12bb693482fe95c34bcc94c479f947628e4511879f1469295e1eb909c943b34d41ea8d44943733841ea8cf693d346a481f49e1aa6a42524d6c3d5079e42024cac9352b81197e355865e92772fa461c42a585860a9243ec1a901e11b761b08b068d6706fc0b343f58bde0fd231dc6dd2ba516ae63d82150416382206ace3b07523fe201fc0d50d6a00fa0d6c1812ac100fe05b81ad0b5600fc2bac1830e1100fe06a86a30d6602dc0d681710306021c01f81c922be16ac18492d701a2319c6de91f70aea58040728e65239a24ec0f045ab835a060405b41ad807e02dc2d5863b23f616ac4c4808f0166086c13095832b3e556443e8f74807f26b44ca81c901aa0c2405b82050166031408280810302060c0d98dff0e12043c00d803f08c612bc0118c0b03c215a421690e925d639946ce81ad2b6652d474b41ad9a1606b24d6c087132b558405b439187222b323e5c117037a1d24a5e47ab839a557a31dd1fb0e1118d628c87088b772b8c176830e81ab4f2c06a42ed89460bb206ac6350b7602dc31d8b5f03061c2404081c925564b5c0688c671b7a47dcada80e515c607842b280d51cc623a45c290c7079a42b231dc0b7010e18d410d863b2826415a31dc11309d20c3c39194588c6b02dc06280cd2ac2041409e8081205d16ee05b81810b5709945af457b85a203d4a504521a5ba12da27cc07b148502de11480b689b70734052842b01a1135e38d86d8899f286caa5444d8e9e53c4a858d5688231044521443b80e64aea208c41d148910162d0915c87eb17b45b94391838a259a16dc2db18f1062e0c58852864727a44f28bca8643346c6fa424ba0de3cdc6078e5883cb152ca5540f98c1e3a0205bc24b08c60c8410d8205016603e495e80b703ca5594aed83230182147cad94323a456313a0f2c1e10ace159496b92bd29be2f6c5ee81e50646072406080d11b7a147c01d8e632b650c8e03d8a2d1e960b448dc833b146d079603d95591d7a293205bc0f904960c8410d8205010e075c13080b7257a118c05983230a8a0794aed4323a666472419683330e561c84396843b216216ac14c8527039a003425483908533123c24c8c8683cb118c05995591d7a531450e8298816f021c384851904c24af49a2851308c6086c10280b3016e5594a9995da816f1c2413092bd268a53c410d8083010e4b5c1028a1d064653b473b913307ea02943d98bb11aae1c0c187872305a60bb445181e50c2a184c05b8f4c83cb35946078029217642e4a3490af03ca541486b43f5a9da45b4a678d65181e0cc685c83cf213d0c8e10280b32ab23af4a62829986ea1fec3e5829881f3092c2318321043608140598401018a033419180f903c2159c2b483f5263233540398bdb0e5a537caed8f4b029a14e419890ef1e5d0fd62b4846301664f741fa95db1e9610147a585dd1d2e4b1c208851b09525442208c4d5038a351cab543f58ad201ec1fa8f4b1d2e10161b5946d0a710fd603d8a2d2942537c2b485670166554407a82d10102101469490ef1e5e0dac1fa44058182436c45743f58a2a34a48c990ef1b4d0b4603d89a681f309840438323019a031412584630642086c10280b301f2576c2a2933307ea10ac47a93370a9612a42a984db18a103e6062941b04c2021c19180cd04960c8410d80f90a8a4ccc1fa854b091e12a425785530a5a118405c82d087eb4ccc04180870a4e123c296918125da295ca068635065d03e6062941b01060334125821b01f210ac2a584a9095e154c247830f017204a429690ef230237fca5484d70d9103e6130808706460c8410d80f90a4e4ccc1fa40f981663ce496080f887eb0c8410d80c503ae021c19180cd04961014184959707ea1ccc396847b0c7610b21fac52709ca0bbc0ee908f099e0fd2202c083019a0314187945308210c8e12584630642086c10280b30e12147c191895f011e01cc8dc84052bb60cfe19c8b9d067d1016059807b294228b45ce807b29165542191c26103ae092c190821b089a020c1918404889b098412583210e12146410d91b90d8e05446ab8411815a4602191c7090a32147c91084e529e21004993832329da1d342a3830f107e1d3c255882b2036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x329465e860f053a2ca22bec36706d21dd40fb8e1f053a2fdc68f8d1d0afa183c3d74e1f86ca0da45424ddd98d206ac6c0c181204d35e603a93969a9b0d9c6bc83d71a8a36046a68ddc9af30d9c69e8d791b9a35361cd88569a2b415481c90330dbe40da139c23b04e61ccc92a4cb186ca06740d4814d0b7d30ae1ed915a8bbb028c61c43418bba2b4c36a8e9706822aea373c91b122e1b9c48843f9829a545c19643f7aafa4c6a03bc3f700ee0fe260cc03f06292e862c3864c8a7714ec5d0493b990646e2437d1e31185216e924886e8ab3221c10982111cb90c463118c1883d73e1c0f58e1f07aa032c7bf41eb816630ac7898029196207ac00f85591f0a1654107858100a61d9c3b790f910b64a842e082d30d120c4417c8f6a8ab345c40f5cd1504523dac7ab8f611a9a08146588c2b1e2600a4059801f00a61d9c87c893b070a15640f582d304b124ee23192b712763a742368f809a2b34547c24cb199623dec7b88f6b1e6229427bdc3a9073a3e149588f7a9ee30bbc6a68c2b1ee2162c7ab8f61073a3dec2ce87890b8e158434486ab22823e247c085870bf63a74a8b94129ee330ac9624f579a9a3dc415c8c2b1e260b5414d82ef0b162ac4251c4a305cd2f6623b8bd89a9b34546c48f849a2b30ac78980b3003e16041d48cfb1eae183c7c34c2b9962353474e8c2b1f0e0f540d68f7e9857353474e8c2b043e3e141d4821b1ee234547c48f91a3663e0e2458f67810e044a68acd151ed53536615821f1f0a0ea410d8f6b040a02cc09680570ede1fec43b846308da11cc23b8f811f063e2431682471a9a3dc2615cc2b1ee20994a208f56985707647b38087242e3e240898e9d08ee30aa7b3c4631f0e30ac74e83d709123e0a615cf8718563d9c7b08d9d9b3a077a615cf571ed608446154f67857e16146358f890dc2189432688790ff221dcacd8f849e7316243d44f3187523e142c486ad0b8e16741ce8f7a9d7f11fc8e24e45a5d20b9a6dcc93713491eee33e94448e3313bc13287191f4d13be7d384ef0e3301ec63990290f7640aa277cdb9205245c47d382611ece087c79882690b16419c80684ef200640ac7228a6f058a1c6475f4e459c8a13bc80192351aa63afa6dccdb907520e941cd8e45204234c48084db99f4e36e48154d2393ba44aca9444ef9da239142778d2320520e7479c4d2389de3b441d48e4489df40ac27787199a460f541eb902117d24092277d3cb20523afc7688e452056348c38c803f03b2021c7d382150c1e13ba38cd02b0b0a3b44722871904363cc47d3860f0f5e390c1348f668e33077c2b38fa7042a0f5c1e79025203201d49c3914f01161c6428a8a069e7340442e6c58b04521732768c22700b9293603d8615149904169728031020a05e41e04ddba86e017a528c227007d0a3e0be94c928bd0a06147828081ab03540358205124a213c45082050f4124964928dda949f228c9ed84548e27293c528451d8b121aac243851d0e253ae605b81830e121abc635848b289a4d4275bc9a9002a255a56dc21b062927667fb8e3913b23f4250ecff11c6a27647e64847834a275495a913e817b02dc4238087017a10d4824903f0a3e145c379914f22da4ad42ff8a1d13a9211e0a48353002e511479c45db9d6e211c76840bd82920d4c05e91a90e9e176c00c4a1b9576490456545db817a46a475c86c305e22b6c05b91a9010e265468485db086a286c4ea4eb9817a0bc48d48adb0e9e48a405b8087229e2654684c435189d2b6e328865723e6029c302874f245205245d68a250af207c4684822e944b1b0c92d40bd86a602dc56d851f2b461974948865905fe2bd493881f521e21c1c3a08087063e3ae42a4884121e607b4aa794e7012a289405e4adb816e12ec0a4874f0cfa1adc32b8adb21e23d1c0fa81de9e8f19f49384adb82921d3c33e86b70ca2195c9148367016e069468692a515b651446de4a4b92f64f345634a25ab4e28920a4c353149605247a38f8d8e9e170c2e294c09e8f0d4c0a48f39ab4602dc25d4f2fa9e65252779c0bd269e42da116cd212b81052635580870292147cafa4149816e02142c485c71752292c1a98ef3045a3cbc8b593bb02920622797c1a127193bce05b84350b12171c2cf859b24e23a068d490489cd70b545574a4b949639aa00bc723002d39ae1a994f1010e098473582870b16530c13d4e6ba296021c05b92b3086a453c62748df8fb2313a33cc5d726b1147637c86f30e1639aa1c6d14f07fd05260d4814925a502de91d80b70cf215543a8851d01e23a0446f922906a6507c0c48707262606a492f86c307fe0e341c590530caa12da740c51d1d024b0a46fc0b7247610ac33c85550a3a3bcc9dd88de9de750d4078c0b7247610ac33c87510a3a1c2466891df0e020d4c1a88e8102ea1b1436093c5292e4b7439c895701e20fb4a2f87890aca468a078c0f107fd22c638488b10e0d3bbe7778ef2816f48ec05b842e9d931d2424b40b78a3a02dc3848e93810e46ca290c30f02360c5205bd23b085e14841a986792476155428e81751d0203140658d051d260c54a1a80b69d271d4425784ad0d5e1ad4380933b2c21148691d8521085d3a463808e090d861b045174e818ea2147439894350e01148633c851d247602040628751286a468c6c487012bae38242b487310d8a439c2aa84b70a42) (ReplayFast.packedGroup 6 0x138c7aa8fbd1e3a21143dc87ad223e22847dd44e38cf2098402181d7112a15bc91a82ad04ca1a9c2718545020a13ba353d23504f61f543318f7723a119e6021826123d209dc132821f043a4adc089935f17ca02ac0c18171017a2b8c86888a10c034cdcae244e381e243c422b8e4f176e180451244dfa4e6138c5db84de84ef010c13080b1259a47a413282772aa6060c0b8808507f202f4569837b26be06ac57188af2b76408a1bdc17903064be494a9004835702140bc8171030603c40d5427781620decaa9804304c21b540788179020a13bc97c82770cc513be11790050212197a082c0f1020a017a13bc9552baa09dc31589d486f71b54021826101624b348f481d704ca48d410f81ef06f6560c0c18171010a545c1fc92f91a2a4d7c5818ae3239a2b145638abb159614141d8901286f74b348f4955303063454890842f2b3d010e90b826104ca077c2b4804321d2554c0c183f90e120c2c1788d15174602a6ad68b891581010e02180a905fe13bc0789553030605c40bc808506f506ae4aa935f035513be05482ff008645c402e921704c2099441986790e6609ec05884ef1f723edc3708017142502a60219171242e19f4a2280a90d4e19e6938945881534adc5f2940a808719e49b48679062a19f402e826104ca03c4a2c818302f2021494a8b772b6a49b487793eb200a010c9ad80b1086a02a44528c9a8d4f118c8b8805d242e098413292f90216560c07284ab1e9e342caa08e2b1f8a3f1c7e48f551f763f0443b8593097e1fc233cc3150cfa077c2b485670aca485c130826501e24adc089810f26be2f949db952b030605c40bc836b01be06cc44f870923d209dcadf86d303b916ee7d18ff71eba002c7fc4521ab5a0ae4163871889df38ac7d48fc51f92085c3478a10815727ac055885a86f70dec07281ab0365130e1878315043654aa058c0b109860a1c11382ef01c65704130826501e203cc95b848b091211fc186810b2b4644a404295172b6a49b4aa3830902364f6c8e380a92a761d0c32093cf03861b9a261c0b101c657041308265021602f40c1951706f63d1ca8a95a70e123454aa34457a522474411242ed93965524470424582160c3c06f82ec8357410482483e915c502c60d5828704ca03c4aa9817102f2021405881b312aa04f400d84c30916568c93681212a8e265468a82290a4212bc12295c281630984132836b010a05e40b882872b82075c07881af08ae086c11482271d72551c27785bb00220424058887f26ba0fb4322806b2b8516ee0d7928d021e02a474f85ba89df03c4277810f24da398cae144efaa8e5704084887f0c8a4d7474495c288af06bc1438265010a57040eb80f1017a551c277848b040e198caea810f28161a9c22b899513524102277cd15126a26dcad342078e461cac39988468357060c24481a3a3da4dc2078c0f1022612240d188cd0e52155c10380cb09b61cc40d580f121ee137c8b68b050cf21c144f888ae840f1ca458286790e621c140789391049e0d941b482072a8e1ebc2a2890c840f334c67e8ccb19da328467b8471001503c60d188cd0e52060c2ab867901e20174065805f0456089c01b90c51a9903c6466867901e2060c5829391049e287c3d784ef040e1b8c5f88bf715022faa277d39103ee33f42778cc704d20c6470f47af960a093c33c836919da1ebc54595c0840f287c10388cd0cf203c49c8824f03ee0da43718a6d1996329403d954704d2021c5144a6d8dc611c42c3801f03ee0b043128ba110f21fe41ba8a6d05aa2a0c6678229222529b61b38b12943f060c5829391049e19e40fb836706d235a46838bff19a63574654807b08e209a46078d612796349c16a8775010e287a103c183040e2c149c88a6d1aba0f5c6b14a6d86d2443c4f68087050e29b2466d5f3119929b667683d719ed233612786790e621ca41b49391160a1c1453688cd2a72551cae084ff1517375468b82c11ab924366b486df1ac5233639487310e0a0d941b48cfd199633b46508cd308e21b8c18c800b1666243459a88cd151929b65829391049e19e41b380b30f5e29b454582ef218a46a2545c7290e621c141b28a8b19fa332c6508cd305821b8c9c24a8b83ee2a2c68e8d03194a55d49e1822717ed2c1612782651bb92a2e39887290e0a2a2c54186e30dca379a545c1f71952358469395752786089c5ff4a839502331c1608ad2950307dc1b28369150129b63d79391049e19e40fb873106ca1ca41b493cb1b121c145368ccf1a92349c6538d030dc62a061348319151929b69c881f706ca0d9c5368cfd1996328466982d506321b8c5824a6da72207dc1b38a8105aa29b41348cc719521b8c5894a818e32341c37182c715a529b61b38369150613fc54047afa722093c33c81f706ca0da465c8d1719da09a43d793cb1b1234f46ae82b911630c6453647af83ee33b49c88cb904d202cc1b38dcd179e305402e80cb044e36b469e90c526ad081e10293c300ba081a33cd1b31f0619e48d994350e52122c3558663116205248f68b8e8cf346cc5fa94350f5e36547c1836721be07dc1b2836926c2330433c8d031a8235146538a8b199d19e60fb836706d226546798ccb194233dc67385810b2a0ae433c4cc186ce0da4693899519a51ebe90b81f703c64dd4117457d83ee0d941b383690eea57042be82691982)) (q (ReplayFast.packedGroup 6 0x3c468845dd8bba4852437c0f117d1216e2c08c1a89e313c4670433586ca0cd2422c3d514ad0ce6128833885071cc4141453781e214da18fc31f216d20060bc80f1173d1fbe63b8e188fab0cdca9b469b8b121a6a142c73305091ec62c48c408c230d948e144e183921842195d3b320e50a0e31b832a836f03c4ab0416d859206da0b4d5c32b0201ec51c8b41037605b459b8ac302d22cf4547952f101e458c59e8977010e26fc9fe92f3037a05040b3416d839a136c052842b20ce016c113821d2302517412c8f6e82d3570c5a0807b147205b40dd9083168a1d1456189770bd2021c13089bf27fa4ccc0de850b02d22c720ddc16d2b8625dc5a0807b14722cfc3a681bb168a021c4df82830d8a138458e8ac32a664ff44378b390a261fbca9a95188ec74ff456144e180f628e4141816d04c24cca141d5c300f628e40438ac327fa26fc59e8141167e2d043a68f0529c906eeae1807b1472021c5618977167e0a0c4df416d80f6570c51c8087066e25dc5a0807b147226fc0de816d168a0d3c5618b1d27fa04fc3ea93090f2a458c41e8823167e138437f85190a1e2ce40898b3d0376066459d8643095a2d0a270c751101a26fc09f95c312ee06f454783632b02561c200842b166e14d404e87b125021d8c36283af023213849ff8b3b093612b405c836e8fab26fc03d8a3902da2d141a78b1d027e1f542808b3e8ff31964ae647d589ca570c56193fd12ee26fc0de8a8f06c6561c2158507166e2ce429a809d095e12a4a9a91e5167505b64df850b16821d1436a8977137e0cdc2f48ac327fa05b4a6686ef1672317c2578b3f05073c14141416d912e1e740b647b984d23cca3d8cae11679178e288834d0bc51ebe04b814107621acc3ca880d105e0f8438b88388f5b06f40df88d688cf119c6fc4727807e0c2a386c07328390aa6154857903ea0aca382d3eb061d1b9e68690b08dcb028c8f943a5874a37f2369cb3f08522d02353c3a51db919e602f822e8ca74e1c26485731756117c9da852c8333066477d83d51e1d0666787858518ca0f3c1eb8ef51e1251d403a854b27522ec4700864f1dd600ac329839d1e1a24dc9d385cf016608140cc83848ca73c3c3008eb48c9f0f949fc4601803e183cacc864f09c513be25785ce89c7160410a83832206306a1ffc20500b900f693593f307fe1cac499403983c607dc9c48039007a34a2246c0ef18dd0fe61ac91a90a8a40c21e8c48b28ee044c05b935c86f718b424e42e195f63d2213bd0f51d050916a4d960d1fe906ae09082e483470f5c90640a99c86024c9e280a90126076410d91b32aa6060c0c0870902f205c40789005034604f455486a706820dac16e83f88347024c07881af218102a604991b318e607842b495530306060408281d9289e06ac054944b251a068c953808d2aa6060404991b326f2504423184af155210d4491946e835703c40b88179181606041b583f9263a236c170806f065502a668a8709289602a403d8e9713fd068e078817102f2302c0c181810e1246a4a3d807b1796292cada80750e4e0b84457836b068102c67cc8fc9057a3ea2049c26104ca03c40d5824504ee02c40d18113256e043c9af817909c606cc0498eb926ba2f2c7ad8b2106f62f0c578833d11aa3f1a1bdca9312f62d6c48985f903861c320d1c245034509de12280430356086c0eb826104ca4e6413d87d51eee47449ae4245808606ac10d81d704c2099413b80b1283647a49cc82ab112a09ec3ea837b0352123486f8653229a4ab41224277808606ac113821b2796081413b8e391fee3ca48b384630b2a160443b82df8fe24d043f9427784ee010c0d5821b2796098413282df07a219e40c183d71fe10f460d593cb04c209dc021822704ca0f4216fc277008606ac11393cb04c2099416f83d1861e554c078808524da0fe4ad2860085bf089c10d93cb03ae098413280f1061219e40c1808524da0b7c27783d71c690b7e87784631e4a0f4416f93eb1e32299470c43d18ae620441e383d11e3d19e6a2c8a652b050b7e16e82df289620047c9931c84ef010c0d5822704364f2c13082651e3a38ac13b94130cf20b4ca8b46799f8a118c1e44277808606ac11382651c564f2c10d8f9904ee0c3c1328fc51e3a13be23184df85a60f2695084df0f6109de9e582651f8a010c10d8f1d0b2a3f1c1308f550d1209dc7e486252aa6118c0c18fc327ca298c43a4277a6f619e20d5c1ab2c0a122c27741ab83560f2405e8ad314de2b3c47d8967038645920d5c4ef0da609dc24580bd26c2060c95b81ab240a0ae43e28fa108ca3e7a369c18304ee0994353cfc70cf30f5c7e144ef84ee09942778fa91f8e3f2433c8f99057a554c0c187091f86235456946798086075c1308265256e19e4071804325ee0ad444e8085131113be27792b709de099435395a328251a9e07180430d4e4bdc15a8545010a2272353c04303ae09841328679a82605c4042951725f249dc86644ef84c20994277836b2ac513be132826104ee148427784630cf215140c18f5b15a61b943718ffa8cf3568caa944ef84ca09dc2908ac704ee13bc2a2818326be2f2a277c2650e12068e0c181a289c732c419643c984ca09841e4837b2aa5137e3fc8876879309848f4826704ee010c0eb820504ca094433c923510da225480287d50c5a15bc07084df0792) (q (ReplayFast.packedGroup 6 0x3fe437e8eb11f46582c3e8883486d30da4b05857f1ff50da61d580051fa23eac753860d025a32b2002c0051f6e3fec7598319825a1a3c44940058c1a4e741d18853003a1f340cc80051d41096e98c831884670cdc03d82a72aca29c456a8abd15ca08cc3e187bf04b50c66069831886cb03c40d081a927461aea18cc3191c7238dc7188e2d1c76389c70b960b0bae0e7c0ea92d086330c647f18fe51f963ebc7ce8fe71ec63d64b0585d725a21f9a18ccce32aca0d9418c836787aa3aca1b2c3d51ff50c6623b831902da3e5a18cc4770bfa05b47db425780f6031488482510626441c051878100f6095c167c0f1220e47dc06180a5014603140d781a1035207648d981e1043e55942b282cf0d7654d44db8d2f172e0a9c1a0425780f63edc12b8f52862709448d98281818607640f0858b049f03c4528822e83ef1eb4284894481e307dc1b2836706260a041b48ccf049e332c078939105aa30d465082bb0c8e33f4a1a8cd306322aba1b4ced105022fc42be836905020c4c2d680f1012246cc127815d28f915f618981f7041e0d9c059936b0b610da6140836501e24e441278c351942332c1328cd306320afc55d4281862616b41b480f12722093c1408ed10c2a099439495c10afa0ea47248bf7057e2f7a394c61504ca0c4c1408ed103ee082c1b283670166021c18786890b62307c6008bfe8c2b1ca418980f105023b4412781f704161cc41b387372a3e09d48d980b3061e1a242d88bf717be0b0c61242818e621ca439b82812a3e0a04078824f27220d9c1b482650eea570430a87eb18620b14653461583ee349c16a8d06850303c4127939106260a04132884d10410a069c8807b062616b40fb81e306d20a043c3822f194e032c1348d350c2a289a410c3671a4e358c30791208f0f0da403d81f706ce20844d290c5144644b41348ca486270c4c679878703ee0d941b480f12722093c62d8cbd1a3a09a441c43138f0e07dc1b2836710b203c49c8824f186a32846658313057e0c647358cce90bb0cec48548598f0e4e44127831301e221360fb87eb1862329465382bf1bc51e1e3c381f706ce0da46698d6101e24e441278c431952341c18982691a4e0b5415d8a6a8fd707dc134836506d21fac61f8d0310730afc45847eb83ee0d9c1b4939514fe0b5461d47878f0e0c4c3f580f127560994127939b107230fc4108c3a9073528441c812d10422fda41cc36900f607dc6cf8ca6904301ec0fb836705aa28d23f5c0f10f0e30d49d58265062632849cd8ccf18da2fc2189c22906251e1e679807b03ee0d941b4824f1a3a4eac65e826504d2268c510464788ee04da2d8c029003e16042ca83a910b112862a5848709664fe41f5864f0a96121c24c84a1093e0e242d88d6b0c8e1e1c21a4647890e51dca3c8d6b0e624fd437f80bd1c9e31a42f245b1970e4fda25fc86110a221742bf8623097e16c432347e9857a4d923f3c68f042e4f9a0b6c12d02d9092e1258fbe8fb7010c04394128f4f121c6d344c38d5e122c10384c28db750cc8db460ba3d2456a2fec3a700d3160c312801d0ec22f64aab86db0dae1fc403487f28bab01d41f2808b085a0fcc1e1459787ca456a2c8c02108ee1d82242c26126610c7601585970412506216cc54b0a4d09ae23d8652833745b403a84db01150266242901d0752121471f40698cfe041c0de87cd054a04fc41a862501b2075423b802101320c742eb87a700d220842c8919080d300940348756813319cc1b0811701b2075401087e90fd61f9c3ed88830336213416c94850132164430585d504d617f23cbc4770f2d20de23b90749043266444594848f2f161c06c862527a51d863b088ce8dfb3fe43128fa28dc71b8c783464d8c4a160432643a5aa7e5574a9f83ab0749193632691fd10ed18fe0e2868a8c73342c03582cb1be9168e23e84ba8aa304ec8dc44cd8216504c06f89b6893b43c4383437b969218fc5d1435baab60442082c0cb020900b61e7802c83d7154437c852a805b0f5484f83d7214e00b49d3405184ca0242016c3d5213e0f5c85388a51de200842c28d99019603340628e711fb201ec028802d02ba021c04081871a52152c83490e703d642ac16586e127d22fec852901508f618e424e41eb890e258c25a812d0d5e410a028cd9908c611dc23690ab214a18b41bd84cc805b0f5484f80cb1ce203341eb90a7114a3bc46cc854b00a20e749fc908507d6168c85588cd08f64294311802d0e4207ac3a786fd097241a424890d71042110a0f5c52722f612f44af87d704ca2064834887521ad00b68538d99119a11ec85285a3215600b42938d77097a1f5c40c887521ae41a4132835a805b42ac8538d990a2600b495c801704ca3c0a016c6d501b6008485385851b32365c6cd8e25034a41a435c86c30596435c91093e910ea21e443d815f10321e0c3eb8bef020620e42488119106e277486587971e7e2f7401681ea919b168c295852309764fc43a78e25257d168e2438ad90df21bcc9f881a480a33bc42c2802106ea1fdc42887fb0ede429c84f80cb1ce23f6403d8d9900a204b482185a315ae121c23d90ab14a2429486b91af20d1168e07a89a704ca41a416582bf21564054243858d1b4d01460658e71016657c402880571e7e00ac10290850f42168a452cd9917d112760bf849d1a51225e1328a52912b) (ReplayFast.packedGroup 6 0x37cc74783f11dba00bc7698037052e017a017cedf0c1e082c1cd802f073e216c13488531d361d6487f83cf07b6443476a43f18072419c6f94039852e00e41ce83a9074e3b4c76e8ed70b3a1e242e6858b1d8254042b085c71d4a26541d5d2eb2afa12b421940399dbe161414b8ea507563b7430783d7079e390c76d8ed51d360fc47c78e8f0072086c1fc43f19dbe3a941d583cf1daa01d4022829709c608bc1f844e381e20a5c75283ab1dbe3b741eb8edb079e3b541ea8ed700ea3b04045817702fe390c307803907f2142427181f521de356c1f4909889c73a9476f83ab1dba0a5c1eb8edb00720f3c76a860f271e080c769856d1856138a284c1ed22410fe60ef85650ace182c0ff43ab9d4a3b7c1e783ab1da90fc68a88286875701d48b8821f074345440b4429781663b7c1f88edd1d4a183c14b8df3042a0eaa14bc0f107e23b7476f8ea50c1e0a5c0cc85850742017410281d714a208747608e8f0d1e44842ca82d30b7a214c3db90f9000e079c1e78e9b04ce3b5411f939e87e30fc407883a11dbe0f5476b808307ae0f3c76d8ed528ea2ec449b43f181e2419c6f9858b052e066476f858501664a241fc8e8f00523a9410483d5070a3b5c1eb83cf08c611ac76d8ed50ca63b6214bc58d07e20a5c76e83f90b9e08a4a9a8ec087f3419c6f9839d0b8e1674769429781e20e840598edf07f237cca62808304c23a9474d9599052e0f3c1ea8ed31d1e3b5476b8b8318260f948b680c5019a439c66243f987e23b7c6ca8ec11d4a183c83143f187423b7c90b8ea50d563b7430783f11be636546038ec1224219f4041925487e33a9476f860f040a02cc1d5cdd907aa3b4c1d58ed687433a9407880b31dbe01eca6f83a11be60fc41eb83cf1db63b5403a895f176237fc87390ef07f23b74aec8db91d810fe600f8edf0b0a183c1d4959919f63b4c6098e8e8743419c06583a11dad0fc676f83d51dad0eae76f83d7079e3b6c3278ed48747537c477923102d10e8676e86a714990e7e964885a86d33d149184365814608e48f5827886c708e413e872d04ed0ab611c82ac8633106c2ab41478602051a11fc241047e4332189cb5b0bd22d5a172c9310bd224ba170c363260d02ae11c80aa84ef08e4611833302a20a0400d41558a8a3d2c19b917101e21cb413b833302aa05440ce832f0e4a1ccc00d8281232a08a4900428183de401213bc239048218220d0c1a10e5a3d2c1308545066e0ccc038808a83431cb40d083e708564fbc2ff957b0c0e15142d685f308020fac47a906724420a0405c8a2f253e4f2c7be8d7720823a1413b82c726fd0a066bb868b0c3e2794a6341a18c0e419c47a872d0a8a3d2c19b81a1185e0b5a0d0d55507e2313a04fc25723ee029406281af034206a41409247013e2f5435791a12abe533a04fc28104ae47dc0d781a9248e028c06180a5018a027c9e586af0b1a1994243847d15c6313c7368169108a0ea485c428181e24f2c06180c5007e077c2b285671a9e0294051803b1cc605a4627400581e2030ca1a8005007e46ba002c0f1286a09948fb80050142030c05280a3018a06840d48d8923460a042b286bb05c20a9c1b48005018a0d54a3d818720910b8689583971cc628e212bc25704650b3e7ef946f08d63f9a119c2e5000a08cc7c891f701c6028c06281a90f020cb41708c73050228ac1898a31171240f416790ce85c347dc07181a901461e0419682e504663e4406180a5018a027c043811305c212bc27487ab0e461514a0583f923523da481b8fa90c260c643dc8a7a85c3118c071878101ca2b7424487092b7e0b82172c0f105ca03c48fb80e30186031404f81a1073d08ce07891f701c6030c062809f034208cc1b2839f807e077c2b285dd0616306433e93ea86cb03c411982e58b1a130a119cf910466028c8fb80e301860294062809f04ae413c189808702260c641b282e5045d0d960ef8aed0ace353c81f42e5818a030c1198257014647dc0718313010e06bc04f80a5209e044c18c82e506ca162cae885c686cb15942b681df1a9e08bc2e189e88633540418c940b271e398c0b443198e4613a4a67431381e2068412b91f701c6028406180a5014606bc0d481e118e60a042b286bb113e44ac00b83971e8205a212bc0a30f0247dc07181a904ca3602119d1f701c608cc7c88257050108ce05191f701c6030c062809f035e06840d48f910466095e13280b18a4202c2119c0f12a020784ab285650d7626dc60195352b59001605181a904a201ec8fb8313220e486412b943506ca00143c082330302580c8134233818603141199565035e0c644db953512e10c6607782a705c64f6c18c83698f760d5a18cc0c5035e12dc6e3848f0f563162119c0a52bbd07567f18faf1fce312c7554005814a0c4caef80c501460294061825123ee0c4c12b83652432441c0f1809f035e068411985a7180608140d780b3018a028c05280c304a201ec8fb831304ae0d9488381e3243208cc4db82d3286a0cdc002825b03aa38dc2c98e2c84b73f8c2c98fca83ab02cc0ea8ff91d623f3c7d1801d106a0e84015876c83ab164c7e88fab1fa63a9c306812d0d1e266a002d219220e096c2e9831903aa15747cd8fa31f3a0014713431987460c6471c8e311c5a38ec713960b25a20e7a18cc3691fca3f2c7d78fe71d56582c18c43a39fee)))) (q (q (ReplayFast.packedGroup 6 0x506c18a4363883a25ec0de8395147a2d5c5ac874914962ce42d98b310f962d445848b9106c6281c18a805d07f10d8e05183632a1256bc5278d0f007d10765ac8ac70cc62d6c320819887bf0a5c1ca808714790e565ac8a4b16ae25ec03d839516aa071426b8b38872b0e5403d8b5916ae2b1c05b866316b619042f58ffa872b01ec5ab81131a3617b4759429796ae2b1c4928a3d072a270c0898d1b068a0a5c1ae83550d8e0f7c5aa841d16ae2d543a686c712f614fc5cb9483161114fe5ab85f323f10f7e3a7807b11e212b45a38b3916a21a9c6384395924a28f403d8b57158e07241ca8b55016e2ce45ad831308321d141a388f1168e17dc30d918b10e22d4c40a814f0a2212b44498b5106f2424c1e683de872b249451e8ac716ae1d3403d897b1672108ca49883f0f6a0e5450385b7009e0bf410c439596ae2ce4211897b0e9a14fc0e4807b014624bc49980452946181c975941103e207bc2f6863b072a552a499d47128fe2d44a6e8b08925f25ec1798b0929ba12ca492cac7124a2d544978401167224cc04389c2926725ec5ab874d292620fc3c59483161224cc503830904e524ce02782fd026924c619d9426925f2d5c56380871386044c68d8b550e9a25ec59c842329062c2425994dd140e01740278df6924b2d5c59c8419124a021c256917d0226346cabe90671dc524962158b471672152c2568b512afa0de404381131a363b941eb8ee8921b12b45a848f1895a10ac1fb48d580f617aca4c45e78bce529a23ad40f08ea3ab218dc13f0635119e8cb819908ce37ea466ca4712c229142ec8a3488eb503c23484751fdd194e07d819881e303c4329472781e21c9a261c0f1098522c607888cc84d703c4135420781e2081a452c0f11831115e0788456851f03c4147484781e2211a44fc0f114a1224e0788da28a3b03c428e487b81e23ada368c0f10da1218607891f4807f03c401f41ad81e206b2226c0f10899217e07895f88a7703c429d485b81e2510a2dfc0f10b7d178607885e090b303c4acb484d81e2488a422c0f11b1920e60788c9e906b03c491f43ef81e20fba419c0f12939208607892668feb03c4a4b47eb81e234a2030c0f100c11a6e078869a8fcf03c45fe415b81e2056a3edc0f11351039e07880e689c303c427047d181e2517a3e1c0f11ec91efe0789430819f03c4067468381e21a0a3dcc0f1245d1eb60788ccc8f5703c4682478781e238923c0c0f113390956078825484bb03c412e428581e20a123b6c0f11bfd1aa607886a88e7f03c4633412981e204a2006c0f100191ce60788a868e6f03c44ea473581e22562398c0f112ad1ca607889548e3b03c4afb470b81e21cfa37ec0f10e711b2607887348d7703c438546a781e21b22296c0f10a590f0607883c0844b03c4112463b81e245820f4c0f103d106e607881b8834b03c40d2413d81e204f230ac0f1212d184e0788dca8c1b03c4a7e871c8c1703f4304c643033117f619d802e817f070c05f45dd8a963fca2ebc8f123cd16f671c812d1d6516ee15f82c1033116d607889368b57225402e435b81e20d6a26bd5030b66108c26b45a786a6568a2bfc21b03ae0ab20eec0f103b90d8e1a783628afb489ca78436381460d8a139d2cd03da09cc5ed455d8396146c0429295003514f62a5905e8a430054ac84509abbe540473144bfab264a0a1fcc04f1be10fc62d98f2e854f0a9ca0543b981e214f41dc822e86df0f5471c426f9bde4ee4719420d845e1abc127420b81e251d41f28209085a53bc682849f0aa60dba104c3e527b101de2a280ab1e95010e102805d041a0814105820900ee010c23b9217124901de10483f90416118c1068205242e249403b84771bf908261058463041a081410a8209235e485c492807708ee3a52105c20d040a0fc41fc85ab04de010c6fe92170c7624940ec87a10fb657947114043841a0fe42d58205041637b40ec80430f4218ec043860f2ac653b21fcc205235d09be1f8820d00f608141fc820b0f42077c31d92171c06159c30783cf07ae24942eb826f1c16383c37084bf00ea519470643f987e208341028e110c76485c01683d7124a1e840ef80751c1e1b841658e230ace4544134914f14fa144c53a43f181e208341028215041246bc79d8f4d03be485c3d085670ad2249478a800b1e5a0f547a1802d07ae456c8a783f91c1d08360788205041a0fc48d787a103be3fdc8a992170ace15a42dd802d07ae0f548ad914f1fe23aec1fcc3e926662ff49da82b487e308141f88e8d242e0fe40ec820f041a46bc3d087db1e32454a1f8c3f9040a083443b87f510be0ea410784e307e246bc3d081d91e52454c78882510dc20b2c2eb91ff0b6a09ba271c205242d05ee316817a841b118c1fc820d10661484746847708da0fc427185088a430fe4102921707e211ac9468508841b085c1068f268a133c8c7f544e38c5a2f521fcc20507f2485c71d43f98c7a0fe474682051c0a38dc23b81d103be07642b38e3904c2385c2eb83d5079e0f5c7188e2f1c6a4e1c2cb8e331c5a188c3d143f9840a0fc41fc81d904c209943ed8e1a87f311ac9468e3287e338ecae58f2a873f086c6ce41b3a46e07cc11f410f908a42841e690b480ef03c40548233021e044c0bc81b280734c6c03f8076805f00e46f9802f052e475a003c7b721f2001a017cea50072) (ReplayFast.packedGroup 6 0xdfe00180dd12a90416686837e81bb003423e80d301ba032c534913101160414135c1490cbd041613580dd01a6032c1ff853323ae390c6498cbf0ffa33d206ec26b01ba003423e862d0cca1abc3558d43020a3074401876f07022f4c9af8c5c870308140ef426b81ba003423e862d0b02164c1c0875910a6003433281df0d1208142e041fb9b3603c46e740dd8b1a0032069c0031b52034c2b38db3079e362c1eb93871b5d034e0fd8c0d01a60e6c8338db081a707ec60680dd0eb2214c0018da920ce36c42c983ff23621a24006847d192e36cc006847d0c5a0f3c06941fb801a000c6d4847d03f636c43558c971b660f5c6d786f30df21b220fdc0530eb2214c1ce800d000636a423e862d0b261cf4006821702f634da06ec00d070e0e041cb40d39b160f5c03a8daf099209ac9e3400380061194236846301a611fc06e40d381a607ec1f680530eb2164c429839d18c24cb461b403d925a05fc01e883300ea439a1f6c3ed10de4adc68c43ed801a344c5f18dae83f707ec1f6886f03062f4468943ed801a373c68c85892a1d07ee006810d18ba07ec62b40d387da034c21f92b71a2510fe065917309350fb66068be110de305a069c10d2752315a001c0030fe21d641f64003801a14c4299847f2bd6110421f800301a6156c310837507360e742298be122d63072229c49b021a4ea4229449ba51e003223fc81b0ffe0fb61c0838707da419c6d88bb919250fb61c3805317ce0fb460e839b02090fb6943800c872f32142e48db086ff126c0d2418f8736377a082c37f020a307206ec62701ba063a135c49b0df21f6a0cdc4a10019041629a85332bd1003608283ed04d600340548396820b0fb4054826b020a003422984d10b96206423f95ff033617341eb8dc312660f346d045cd833637446dd83cf1266364a268c26b020a007c006858707da066c3f88375073a11fc2688dd1079e34ac6c944d187da066c1eb83cd1a56368223fcd7b08d70f5c6c1445388a6315a082c3ed04d60034082847108d60e5c60b8dbb00be43dc0198031100104161f6826b020a305c23f80a918ad11fe1358dd10336003401083cf1b2601d49cb8d7b103e419c6e74105820a0f5c61083d707da11fc8338dde88ff003401083d7103e49e46c1445387ae3182082c19b07ae31840828c2087db09ac1f684d104d60034229847f08e211ac1cb928d1b7511fe00f819b001a0f3c06680c507ae364c1058d7b073a014c89b88ce88a731840cd8cf900f600346e88471018a033429885330b9a370c87b847f02e2021c3098a5b08a629622e6c00d003e46ac1ce85cc89a309ac0cd800d09a2033406285cb0b9a0f3c1eb8d93041635ea2e6c19b1ba2360c1e6820b1b41172e1ce8053226e2f62268c26b07db066c06583bb982e0f5c610426b833621bc0cd826b10aa0eec03a864f17620fb45f0839d18890fb60cd94750a960034298847709a20fb41cd839d183a30442da87d710361ffc2c5838725122f9a1f6c19b0c9e00342988d83126e1f5c40c887521ae35440c38b9a87772154135819b0a96003429883bb079e3024624839d075211dc6b68d9b0b3a0fb46c787d7103221d42c595010b9a435c6aa892b0b950fb6299852f08f612645da43bb90aa066c13593f90a9600342988c611b4230841ce83a91b06377c1f683eb0b3a1e243f588b108f6370c3eb881d10120eec2428cc290ab4ea40cd426b83364ea40cd854b001a14cc2978935235609ac49b864f1716215424c8955879e370a135c00d126a46ac0cd854b12aa255c1358c5292af11dc5ec84d112ae1fc24aac00d126a46ac0cd854b12aa11dc5ec8b810fe211ec4abc75900a630424aacc61079e312249bc19b0a9600346228d751b0611dc26883cf1ad924d600f802117c11346298852f08f613245dd419b801a24d40cd846b1b5211dc268419b926a36cc0068937033636a44aa95f30219066e4ab85310a5e0f3c6c584c903362d924abc15d0306061c0868d590dc22fec689847b178a256249bc935001a36cc49b810d12aa36a44ab815d02fe05dc0c383c11ab21b845fd8d1301de49d44acc3cf1b15255e1e78d8b00ea2dfc06180c900ba14b43bc4955abfe20641e788751b16435c03a8d5904ca44e249bc935030602a412b80c9037124d66d983d71b5d0e1e29a8533070d2156299852f2356581c5c5455f8b0e233c88c87f30abe2152499c4990411207e1cd88cf226e0dfa268d56f02190e5e238847718ad0e061cd837e801b37a41e7800d1b49014e29a853300560e741c0400d80ea36dc1eb8dd7001a309c9cb80cb1b0e02a40cc826b1b9211b4af5881f0fee31fc8338de4801b36dc67f83d71bae161403a8933011602cc06680531b0e0f942cb84d10ada1db400690e7072d014e00f85350a6600ac1ce959907023794401876f00a608449e58d4a9267007c6db8183033209ac6e4846d2bd6207c3fb864f06ea0e746c342838e560a0c174492f9466402c5184925810e4822478c5390fcd224e890868b0fa52176414811b23011f163e28ac68f971c84a33461f91c2217447d4297977e0a5c5a4411f823e460229fc3af0c3d0efe4c983bf13bd03e674180f91c691076357872687f3439c64e43df8e8a4ce21cad067007e173a1b1ca93052f0a5c1ef89c30226346c1ca8a3d16ae2d6452580a316720d8c2d995f51d9a)) (q (ReplayFast.packedGroup 6 0x28405b80a7031e2aa47299353002e07842c59445086a0752057c0e5031e029c05780a10daa05740fd870903d20d441588aa923523ee47518bfb1f2d07ee072818f014e02bc050870923be07a41a88aa9295607842b481fb1f6639f41e68fac83f707ec89582e92816292c08e8075091e48e423041fb91462244525419b91b6502a0c7c18f19a2066c0c780a7015e477c967419b814e02f405780a1016e066c1a881fb23524b9c21989291f5e01ec47788cd11a507ee053818f015e07a63a78e9083371c240c7c175030e02849e28e43235a53c413e4175817a029e05080b7086a029a0a9c59505bd029e0578229044e039405080b71246029c7f38eab2aca3f9423b83d71fc2147c59c40a7815e086c1148227014e028405b81531cc605d41a995a3097505d65548e431141054e05080b7037623bc1a994f12649029e35a80af06121d3c07280a1016e029c1a981d72296568ca788d57089a5304360821b203620d4a028431125238540a995c12b61054e8f98ce5097d029e3a78175015e0c2407280a1016e0574113821b02a60ac40538aa9031e10d4ab2418f9d5e0f5cae740a799a209ec13f80a71a8d05d636394d282a71a8c057830901ca028405b82b102a601eca6f8275083e10d43c38e1482a702bc18482b10a3e145c11380e5014202dc0ae817502a612644919337086a46620bac51f01ca47648718ac7030e51520a9d04508b102be0ec80a106a6052405e830b062a1c24ad180171aae1b1c07280af050e02140bb817f03be1594426804327d6281c086c8a323b102be05e830b06a60c546ab80e50d861b1c3608709229653c405080b7010a05dc0bf914f21de04f405784311252390c13d8a891c2a237a084d56d1d5a56a2050ce930212028406280810196021c0e4870919a20d440ba87d1021a33c40f091af246215946ad944e821b032c87787268213028428f8081018a0fe43f54105a7e21e1a072c1810ae90286086808701421cbc66b40a1821a021c08291f7014206bc07291bd02a6313ca2094df0212170c2e286a1044904260e480b70976371c28f929502121e0434941538102353c1e194ef156e27f428b81e92b99039608680a1020a021c07283930b5215b46a781532882313a0a9c0c3013e08ba072c10d0186039405b80871cc60e8c7f18fcb1c62249400f8581005602cc1c288cb228504360868081039230e406880870ef2039c98b805b0026473ca31410d839230e4068805b010218ec0a58895016e0434060851f096504360e48c3901a202040728087020a1de42968c950786016c31d8013030e043403d8bc8821b1e7cb099230820b072408240e583920394082c0a5187203440868175030e016c052808103921de431d852d2b2a445c082410d80b6029404081c9112a052c31d80c12b2a145c082d14f22ae15b49c040e5816e533a06ec2330151034e08980b7224a12d2006c47d053d001e0ba828e8007001c001800d007b16242ce87a88007000c0038d71001a1aac01e858f1af500f6001846a800f001c001800d01ba054c01e848701a635c408681051b5218b424c93c71b160f3c6d940d3801a121c001819b188a04146ba80f11ada0f3c6c1403d800e01140a980dd0752034c0069435000614cc072803d19de315c6bd8215020a36ec24c8e6f045e2852072cd371ab236bc072810c82a70034080c48b01523d9c8d940e587521604080403d800e03741d4858101a60034a1a8003007a03946228d511a5a040609682c508e6058c08040e5800e0114069800d0b1a0394450957d22de390c242822f014607bc27040e5800e011406e83a901a600342c680e5045e077a072c00d0b1a50d4298852f1cde16a44ee8041175e080c0a9912b172618bc2a984ad093a198206ec0031afe36c40cd8dcf07ae377a003c003000e35fc6d88d311839001e001800701ba30146068be7175e30241e78c2081bb001c5d9800318fa321464c8d79079e3202003c00d01ba2fd400340dd8006338c66c8d3117e5001e0018007196a32bc6618bed1af20f3c65940078006001c6c18c211a6236ca003c1e30086001c07240d3801a365490b8c6b040a2fd406e8c1d17e6034c5f38bed184203963e3860f0529037606e800d17ea31ac0bd80e51926041464440e5800600340728d7f19ea32fc6ef8dc104d211b44508a93090e0f5c6e740e5820a33a40728cb6820b11b4af6887681cb0ea42c08c0f1f1e183c17d40dd801a2fd463580dd007a31746168c37186631842c083a90c1e3e3a06ec00d0b1a130c08640d3801a31ac5fa8be717e62fb40038c2080a70394907817102f248448fb8123027900f600680a92366033406280870371000e00680d3007a000c23e80530b121aac32f839d01ba0eec00680cb14d20234135808a81bb003423e862d0a964fe437986f9020a12c2029c03d031e00f4029839b0059014e001803d00a603741cd839d18390376006847d2759014e0698075001a000c23e803d01962dfc898826b031e034c03a9131001a000c23e80cb16fe09ac1d7803d07360f5c0fd4003807a034c001839d18224ea46dd83d71b8500f600180dd19d201ec0698377001a16341bf8d8f00ea51d46e183d71b76152c5d88737007a098465b93a91822014c40187590eca214c18e949f19124a246e0403d8a6a14c4299852f2456298452a803d14bd) (q (ReplayFast.packedGroup 6 0x1860e28a45295a20f4431874d1472016c0228a49241617a487689a700c20bcc51a867d011e263c37783710dda29041648a3d0d721454a7c8cc8811f01141628efd022a15c2030c061209901ce0098a4280e3004c2088b8d28f6291451c8a4720ce16cc065904a80c301149329293022a03d4067814b134d004e5c6805d00e2018406381cd00b6032c061921109c2004c2968073064a3164a01855727f61d4caca845280e701c4065805d0186016c00981cd00c201cc25885370296031c06082350db6146c1338363011e0dc4ad9408fa0ce567c8908daa80e34cc4030c0c700ba073402d80cb01860184038851b2422155c1a980e70f9501c606580c3018e07348338f4b06ba023c0388b7907461eac70e40618186032c063805d20ce016c09180610ea6130c1ae83388987030c27084b680c3030c09180cb018e017483381cd00b6562462c895f0672144490884e101ce0cb41a080611c3a0e8e1d195fc86733d2c017959f290d031e02e906701421d4406383550d8e1c34a1a8aa10a3250740f085690f7a087494e87bb096d031e386805d01421d44063805b20ce24ec0f0858d0c6a005ca2284c300f60ce44ed8a4b228d130e34c947b051d031e0e681130372031c27444b18ef2030c073449b8cc653440cc44838e461cac399931d0df9024e043809288ff0b1c162819888d725ec56382f31611116668d828e88af0fcc8b64453a3520c3c227d16d208111063a7910a85bb1ac435082dc809b01344a8443f8b6a171a20fc2531682101e2038b36881f13fc8da43ff90fe471cae08d210c110ace1579513056506ee41681ba87f323644c8840911b90fbe01786e10dc50fb636585b48237169408d43e7a1f21f346df931087a725b42f4896e874325742f4895a86eb183c016428f9d9e0dd41d083f90c9237c476683a9051e1fcc3ae83e707a63b1c751949f07d90e86a8083f91be20f3c76283ef1d4601d41d043ef87ce0f4c1f78ec687f30f4c76393a907cd0fbe1ce83ed8c9e3b0a1f3cecb07ae3b3a1e9c3d51d9d0dd61e78ec4851f16141ba83d303320f5c1ea8ecb1d8e12842a593a91d8637c41478ecd0c023a8a1e9c63d08c62bbc47583cf07aa3b140788ec6879b19140cc43c780f629121ddc07b14910e5e21194ac872706a426c43298c4a0b0caab430386060ca44a340078f12001a1c3d30514250e1645c82f087030464a5d437f8de61be40d2435383924a54908434b8232070c025834a86a3134c43d434b881e2c4219ac45d253a4502194c0f701fa25a2181c0f701f626c210bc05d1c6d06867f182171c610646a80803b0322537c21686070b32020c04380cd28ea3df4392873320ce55ec01f944f1256495468694f1034222bc2278d7707dd0646abd803b085a0faca8080c5019a3df420085990be6419c2d6803f289e24ac2e381e129e2021c42e81a12442224c7d441558bfe10b2091c11303921ca201dcf7d0a96334401d842b2a1a021c1328155115d047e091811e80773df401d858b29d500ee01d842b20ce152c25784ad0322031466894df039a10ac200872d2a1a0ca41b1826729fa53d41a8830306960d748684303866a020498e853921de0c0a1a8c4cf0e210ca60f28bcb19164f5a01dd4df0856419c7be854b19a200ec19488e91fe654340d1403b9efa3344a6f81cd0b320e4c1c7803b0f5651443d69321095205c4440824514b90ca6a6f954b07ae531a191c3e708590b3e9c48033059d0c7627384d485f71f0c2cb42e18e5619ec42f42df90da433216ec1a524e61f6a16dc3cf1fb90b3e01887d085630f447f342958a8a22ba147c6ab1efa27f45d4851c84d7195c3288605172d09a64fa89a106762802125c58d04d206740cf876d049618bc36386c50de61c8413481cd286a02849e593130dce08cc14a8ebd0646533c836424b84d207340ce9435014202cc317828f04d61d3c37c90d5062a1994231944904522fd4199934b04960a5699394ed2a4633aca6c93268497092c1e98f74851f09a40ce819f0ed909aea1a87a70e0d09a63179435013e511c07387e705b60b74363813d065209a406881e103be46041848665115602b2134ce1300b9092625c87f90965000e00182e080d3000c034412f800604ba05ac003016907ee001871e8377000c425418f8df61bd40d24175948e135c51c41499d6611cc7f940a79f5e3aac12d8e311f964d9c5538bd2814302848d980a6814302f405380a10a3e2f540ba821b0292028405386f90c52194435d80b90a42063a0bad217014d02860538c6b02ea028206ec0dd1a7105d61a991d1264902861a98149010a029c050858d012605d43a7865908ae4554116856d078e3bba0bac0a1029205d48e3418f8c5e19443824175814e0524050830d2b820bbc31e80b72a7206ec49191351e5e16cc48d414982ea02f40a48353014e02141308c6b252e063c8e8929103f61b149a586a90e0907ee6ca914f07864c4c1ed874f256a118c0fd83e5046708947f283d31fe508961ea939283f727641eb8a1c831f145c28f86f9229e1f6c34f92b482eb028405b8d0881cb3aa41e78eb2815f0ae41628f9d17c63aaa053c175031e028455481fb015e03940c2851f014e4adc05841fb815e03940c2851f031e028405b81fb03c2159c9a992b7262e092421a82ce83f702bc0728517208a120a072c0af030e) (ReplayFast.packedGroup 6 0x960ec91b3113d008e02e805b18c500862f487450c82008c85e86170e2a0082011c6410e361c5ca57869080434624374401d8c821a52004c42307e10006004928d001208cc23d8eab004e00840008faf0046117424c8fcb092238c4096801d040a0094aaa8767014e1d6410f913b1e410006755802700120084114817b1fc63f9c23b8000804f00a490b8eab004e11dc7f34029a51a0022013c021000245c47f140098012009c08a8fe6804f18f40048463004200047f180271d561224119400980123aac054825702450026004802700123f9c7ef846f00a900267ef8009020211b4755400989c600a475580550d560f447d7916b0c5e0022014c02900aa1aac9bb862f1f3a0afc0a54055804200047f140299fbe036c0108e31003a00a47d7812d02061dfc3b480551afa3f8a02ac021007a00960128e30805300840008fe3045227e2010ced11f5e02ec75590671fc600a47ce80211fce191c5d98f2080433ebc05d8eab005216340ef8c07004100a605d80af1d5500260698662800338c42d688770fe21edc0008eab00123e7407180291f5e06841d98f2100aa3f9c8d992170b1a18bc86f944d04a206cc14295ab03e6066c18b82a91eb2019c2e9823680ab21dc3f9875d0fee21441d4801f019d00a643b83a90b0216b41cf8f210086054a004c0011d5638c40048faf00520ac47558877075216041608fbf1fca18943fb885114ce3f849f28689062a081410d81531e4100a61d4801f15ae00a47f386250ec203042448fe080530f447d7400980023aac71883a90b5a007c0d0800915ae031c2458fe680130af415c8106800338c407980011f3a03fc06c8faf057635f2000ce3110ee1fec3b78785075216b400f80291f5e06840968055001200040b682c5020f052c7f34029820e03cc43b87f110321d641d485ad003e3f9c0148fcb04b600ac9b390ff025e3f7c3eb8623026e07440e988b71e423d64994821b03b504de06d83db10320df43d18067076e11147ea412f8b5a45045fc82d31e42010c3d241078b1a1e9c11940ff9d5638c443b87f110321d642d69565020e3f9c07f86af0466164c9b384872791041e7558f9d1c6221dc3fb88510ff61e143f887cd0b5a559409b862505860ca433f8107054a1e5c272859100d21a340de8898805321dc3fd876f0fe2206487c82ef003e16b414d90eb025e3c840218fdf03a20f2401492df01b61f5c5f78b5d0eae015404a81c3028504de7f08eab1f3a189416180c10b2104be8a090eb05a64a8479040ff9fce03fc08ac487046503fe7f3817b1fbe1abc2c682ef0b022f546d386211f3a110c24880ff233a3efc15f8af12ae63b2456840ff8d5e4ad42c68da7096a0c648cf830f033e4f52067c5810d1e157c44d87e9058e03047ce8fbf28c23f82057c0af00b900860108f20818f1a3c2af40bbabe608ca013cfdf20ce38c47f38587004e4f2c7ef846d01b638c47d7816d00af55542c58f00804f1a2435a85fb1f5d0096aaa93c11f95008e10280211e42087c7f18e31025a3e7415d82ef01b203ccab28d7d020e11b423195b71fce3f7c316802305a600940538491278e313a012cd2509324e3c9e3910480473e7415d80d91afa118c07995b7025a041c7f3846d1fbe18b41238fbf003a337c01180ff0efa1dfc3e687690542015c81e80b31c85008e096801d057605840af80230ed61f8c182402380aa015c0128027025d00867ce82bb05de036410281e305aa00841178e31289e0074096802907ce1d9c3f08055060e1a248bb402184563f8c7ce80210c8e3f9a010c5ad05de078c117802300423e7416a82bb040a121c3d28fcb1c8a2aca011c58d0042087479082271f5e08ac102846308da3f7c3168247274a3f8c2c08f9d05aa036415d85950046214c2e09545006e4e0c24c805f0b424f1ca0483fb0965008e7ce859521f21f3405d960903ce0a847e5802304ce0c5c81e8499273e376a010c0f32b6e089c7d7822b1fc608747908f9d018e16347f082d505760084067836d15662ae425784ff1569033e7908faf1f3a0b5406c82bb23aa198434086210c5a2ae41518fdf0f9e1e4c3c184f7192100867908faf1f3a0b5415d80cf0042045423e8fdf0c4e1e4c27a9182822b088417a92b5040e2e72067c36d0cb22aca063c0f31fce281409b40af844e3ebc0638227015e3eba063c22b043a089c7f080cf018e0454162814ba86a3efa08ad1b30c5e3f8408a95d5095e50d47f0814b1e8e359457d414b9f7e26e47f24115814250d432c8fbf066a058c7ef84691365033e07981d52a2a0284a1a8fbf058a058c4d740af81e608ac11380af03aa1634a5c40af8456089c10e80cf1fbe11b4063858d0c5e121c33382470de63efc39b80af24a6315456b40c784563f8c0108581043a3c843448227040a3f9c95382c90c8e11dc7ce855f2a8a00dc942805f0d6e51145ed87530722031c7f080cf1fbe0c4443a887910321e0c3eb9127097a515a067c47b0669031e16480c115fe2c0453e83d71acd030636f8fe4811f346c017407382260a3c038c30313a5018608984588027018403d80131e0a01c456785ed00e501c6030807b002601c4782807381963f92038c3f501423c142f6922113962604a038b6a80c32e34009841100e201cc4b08a2d00ba0114522874d00c202844d380f529063bf451a81151181))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec443e838c84531aac11485ce854f10d41548f390b321aac4fe856f0a3a00f48f683fd054d0aa679c86ab0142481a153c92922b6043a152c41b10b50a8e8b68178854339d473c429ba29e05e20c0c1c7084a524c0c08efc85130074524427180d611dc6fa41438aa6050a133c33f0d8e3d2a12dc6d50935095e03d85eb0b79092636186c1145e34ba00cc74f1f1a006211fd15b0475081e2c6927f286a46cc10390dd2856480411f893a848f091c71e8e40848f0e741d4900e8477068c45a41f9885e42fa007c00f03f24952092c5f70e9a104a08ac115024a398a09cd545006b08ec7318ed11cc600c401a81151c8609e40d0801114d2022c81d8287027206ac4ca423b822a017c7314173847600b208ace6300ba016c0098247022a030c06491811766517208ac115048e092208ace630046398caa28013022a583c30185ff0106021c052805d00b640ec953801b223605cc06488292a5a448208ace630026020c731805d00b6095c00d903b04ce045455b825a84cf047433e812084b75514731805d0026095c81d82532376016c00d9121022a183c88683c507860dc42b685670bbe11ac0438107049a1cdc0d78359174d095e0118e62849346a481d42479da2398a034c54d0a9e0694265806884831084aa7423b8c1e0f1a11bd2cd04760b7a11ad225051249f2110c981139603d4567420f841e08d41109048846b1cac391849f0e724e0435384db0491088610791df25221e04399822101962312110d5a102d200a41319230841f083c24394352521083e106851923bd083625c8687235106ce05089a68303065c8bc408983660b32034c0690111048e0df812282f341941ea83cb20d500860bc80a1004214145094021940e284c27f8a0d142600842578181095228444a98a0911ce070c3a189f50c8221ac0258a02830312bc17f40219426008427f8a0c804300840c08505140d06060108a1906e2285a010ca1302f212bc2dc84af0302280c507841914220bfc01089f48303021ca394179934205e42858a1282f305e450689a109ea141c2728181140e1d44ac4805d08562ddc5018a0b095e173c25487510d8a1a9c17f88c4830326842838a0712a612bc50184a91412239c0258a0f03ee28442dc874905fe448a0bcc501134105c627887150701051e3558f39240e166c2cc818e824315c402e4093a3d22d2a040c38505fd014e0498053096e1abc0548087010216ac01f81d8812702a42458181030605c40438353010216ac39f81210e4d014e1e88053095602a404085ab1149014e1e8817102f24adc049814700a602042d5813d007e028c8ed87268127024ca7041e785963a820edc5bb28a907562dd82c3005d04be097900905961c62097c2bf2851040e09781d880ff040c03f41d18d9e32aa0e4c20f0b61057e204815e836711fc2ed4147833e051a083c10700b9031e36780c6835f196422041a198a20b3a0bdc015054d05b612b80a882c74c740a686370659058691890d282bf13d43d7415385de2bb20a5c74f1c11051e0d7886080fb1f0c03e41439072185209cc2b30906480209bc4ff2a35013602695e113ed04be13287a12665049e1ab80a106a9048e2f483de822b448412c8419189e0cc430791ba820f0324258410384c627ca080c435000103fe2d282f881e71d4c6c840db835e09c2069c223007e1ab4555830f240e092c9a140cf95962b4c26289ae818f090419740c18b861a6a05dd4f1249501e666d87db00f2049c09e40afa9562c5c8ec40a78cfa4952044c60d08bd01a6909852c80cf003c8978c5101120f02013c2c300d100763a3800921fa0714004801d29120bcc51a88ed148a108c2f4913d1ace17cc4248a22803b07140048a45072e108c42088ed10ca17a489e95211ace1c5c2f989ed14461bac424863d00261c9c7db400980f6291405383010c8201ec00e800914850076033807b0daa51ec05387430c8202bc51f84a9147a291407d85b3003a04e4444804500962054476802709b6288c51d840d073a495a057c0a70c821d0c03d806728f6537c0a3849711120ddc1bc878f1476321c63a88ec814f5724033c067095e0dc4ae3406783b2029c03d84f9015e019c05d82ef05e628d433e920100f6291436a8027144617e49058423018217a41d494808183072436a80130bd239e4741808124220314a2940bb8daa076405384f900f602bc0338a45004e288c2fc842301760cdc1a0814d002617a473294810b5a0ea46f58e511a02083205dc4f900f6291405d95c70bd213ea05dc6d5014e13e40e2807b148a0e5c41e88631016108c90587990bd248b451b8a4107b2145429f40af8e8e0764a6f807b0166493451a83090cfa4b3c55440a780f6269c07a8349014e1b5427c835d1ef200bc17782f3099a28d2053c07b134e03d41a486d506ba421c017406780f623b2014c02729be00a491840398e9e27741708cd52bc500a60508484804f00a4a5094df004e2f6c0f180390d4901569fc9040807301ec5228885148d00a6a508029095e00a40ec94df17b607c4918803900aa178401f4055a9be2f6c90c80290072009c03d84ab147255f499188c480730154a6f8bdb0052009c918807b1a7600e4a67806680ab009c200807b00aa13e2033ca4300ab011408b958f26464992014c6a504ce0dc41b14027a9be0764424807b1469) (ReplayFast.packedGroup 6 0x13e40e282d10e9a14042a3883d22c624c451b86c702e628d45cb828d148d05ce03d8275148a528401084f9003a028416884010af61d34a6f8501038a151c41e9163126228dc36380eb114e28fc41f878b21f604cc52384ab2b8d03aea3d82f3172e28d200ec025003a09d44978fb7003a2b4c00e8275125e03ac01080cb159a2b3c4b3817309fe095c0c18ff281d728b400ec02101d600a400e40eb81d606dc01283f51f6d03ae0db80eb2842008420083f516de284c5b98985038a0bcc58994e316e617cc2fc8849153d03ae01080eb284a1f4c5b5817b0be617e44248a9882f7082401080eb16d61d1457a87d30cfa50940129201036e0d1c2f784012316186c5b2887110d21e7443194cd16aa05ec4e4850b111905ee012851506a60d5c0bd921081d708240db83470bde100427f81c509f605cc91e905125fa03ac38b86bd107a2354431906316ce2ca437788110a2a12ac9a482c91d7e3c1a104c1b7068e17bc010840112fe2604104871721b108264bf84ff0bde53a20dbc021147225841448a4282e70fd403d835d1e963f1a0b7c5f31091050e01e803e825301ec2f682f68237181c92540ff928a26ac5e689be81d72d5c1ee8362815b07cc0564063804210b202ac191254d00ee6b380631521008607581d9010e06dc01084af007603ac18a402180aa03ac01081d9010e0a5c07f9475025226fc283811b0a96399c7778b0d01ee0b1a094c0ff01d6485c0758021052e015421580cb154a514413840ff81fe046e075919f007503fe01080eb052e03140e681431549015607590170075008601d80eb202e00ec010808700490086075803b16ee032c010933701d60d6c59c921703c9008621580eb2bbe010c0658a030042152c9d8403b81d6032c01d85ad025203fc02a8213141e183c6f5943880ab03fc094803b0b5a10ac06588c502d2046c02a40ff81d604a407f803b0b5a12b421580cb0b4a577cabe804302d2283c178860f1e2d04a6065842b01d603fc01d85ad025205462a595a082531d4c094933723de19f42a5823f0f8608ea094c4ad071e15b42a5823e807700ec07f81290a9608ea01dc0ff025203ac21580cb02a20154075803b03b2020c07f8753018a07340b790ef0506192a0b7c0eb05e105460168e8720b2084401093f9218504a63a980eb0856032ca3a807529de0f1408d87c30c964acc33d8209025205a417888c482534cdc8f78fb481ff03ac21580cb0b9e054409480ff22fe3ed2094c0cb01d6173c094811b018a07340b482ff041623120a8c0eb0b7104a607585cf0856032c094815105f245fc79a85a506ea37aa0a8c42b00a904a62e780ff22fe15aa08dc42b28ea3dca07fd33701fe55da075c1290196046c075943e8237046c07592188237032c09480eb018a0734215822f2bbe05446b981e12366159408d81cd266e05bc2b580f32a6905be12c82031f6e1ee44744151885604a4065822f2bbe03ac01481ed266e078412c85671f6e456c844412981d6009208dc16902e637aa075c0c50856032c04180eb007e046ca0d826503ae1abc18782a521de1fbc7c5824b27d5046e07580cb18d600fa075c08702a203ac030816f0aa6152c06281cd095211f408d8265117e1bc4094411b8952032c06281cd02de14b48c08553010e10ac08d892b06b2098c0f786d10c1a118208dc16f08fa032c21580c5039a14b48c0811b2282054407580870372152c0448d1515a505be04380c5039a06e40a880eb0a96032c21580610952123c01e822f286a2774462820f23aa23d48ad816e841f152c04380c5039a06e4215815101d6018424794352106113a0a8c087018a07340dc80cb085612bc17a820f118e05441328087038201841908258841f032c21581cd018a12bc04381b902a20994043806103820c1411741c1807a3e320a8c4af010e054403040eb810e05442a5808305de032c062842b235243bc08d876d230203b40758dbd05d2083c25b415185de032c062854b08560b840418301235243bc08d876d230205440e0835905290c06065842b039a031417782e1010606dc25784ad04ca0c04117830513ba4604190882904b10c16177811b04b2010419043018a9600ec2e185c505ba0fb414a42f58b4a2172173c82923010b862a58f4b06ba48ac45741818096060216fc0a102250b5613088a085a742a497d9184859f102495742418482418a166c545055a0b5a163c60f1315007603d8169294213e400e83ba8583272407a8acc857b291c51c84d714850aee363834f1aad0ace542959d16510ac607d83cc855326bc4a282a785e626ea114c9af128a0c044e6411d98ee475408e41f984b2108c3e9415792d603dc07d89b4828f2df4147411d8d0246a2069cb41082a243a01ec157028e1aac2e790671e72167c01e937301a6112c08e91812bb1051e0a381570d563ce42cc89fd0ade14742cf859b007a2b7c90381f9045210ac841928b0f620b9c22942298d5600f479c859913fa15bc28e815715be481c0fc847d0b1213b425c91bf034e445c8a741f9ab0e12e46af8e8082af051c79c856f22d60aa479c85990d5627f42b7851d007a055c2cc859f0ade27f42c491ed01164f8c1fe807503f2043c3c695c282af0a9c79c85990d5627f42cd803d0aa610bc1c982290d563ce42cc89fd0ade14742cf803d15be481c23e81572516)) (q (ReplayFast.packedGroup 6 0x12242da822f271e37d4276806b075e0b2450d40e581ca028407440e58126028408982ef003a0d3c07291a91496500407691df2a0e2202076c09301ca00748d482ef05fe09cca008a4b069e0284089802123ba1e1c17480b902190396072809305de008402a810481cb024c1778021096603940f482f081cb052c94e81e91a65024e06580630126028408980ed00c21c9c452867d0e9e0394ae686c51a361fd477740e58226008406587870646064430383eb1a3637d40b480e481db028404980e980421c24a7888b0812700742d3846300c6024c36a801d019603a41a786c705761c2400b8703114a13942898489051e1d8c1108401004248842a180ed12ce22cc0948ad081db1d8c110801d004212e408d9221080203b44e6894501fe43ec4d08157137503b62008543107620bc07a898312fa16cc0a086d9266a0f3c38a84c681d3024c20080e9026a26fc58e8b412a664ff428080ec826b03a404980cb026a05cc0b7817b20b63a2c45283a90d6a432209ac0e90042488403180930196100434494bf114a12e42a48135107e20ec14788830fca088434a85b305960b0c36c946b0e2a05d407a831b12e905d64de89bb228a44ac55189c707ca144c14c416f81d200849108093080205cc0c181750a8603d441d882f079e05ba0c1c021244226044a2897510460cec09f924e82f70084910840102f6260c4c0894512ea06bc3a68823067604fc4be883b230e1afc90d417b80424884200854310761f940ba82cb01ea0b0c4e689bd228a06bc4e34175880200849108543107a458c7b6811902ea24c44e684ab138905d659584ab164505cea6c8501035e27320b7c9cd137a06bc92089c681d30084910846301261b542008ac312ce22cc4d78abb159e1404411883b105e04a456881af1596286c49f83b506e603a40b785af0bea0f3ca4040e9812626bc280802124422b3c411883b105e100436a84631586259c459812915a206bc50d83cf01d105be30c86230ac503a60498063135e14040109221159e208c41d882f08021b542318ac312ce22cc0948ad1035e286c1d780cb20b6426c1f580e8825320fc44186950b6604a4a1e4157a40224f48954129a66a19b433785830bcd03b63a68e6881d7416c1e7904681d3032c452874f0e4e008421680a509da19f400e80cd010614ec69d93ea8127024c050802101770b044bf409381d6024c09a828e812703ac050801d0042032c39388a50e9e06bc04982bb264e02ec07495cd0c96447443780e481d306bc3a7872d0d861bdc0d68821091e3bbc07480ed091902ee384886f005d024e07580cb114a06bc01f80a1003a0084ab38093069e02ea049c0212ace4c9c566897f164e27245b2813f09ea4c243ca87e5105e490c92e8231012503ae01080a1003a032c09488a50e9e4c7c12f80a10042032c094803f003a03acab380a30fbe09f2075c0a10042044c0758b5480fb01f459740eb81422e5407585232876039209ac489035a1c22094c113051e03ae0ab83be803b0084075897f02f60b045b58a4302e617b400e8eb281d703ac00ec01d01422d7a075c0eb12c226042f6896702e600840658401026a05ec91089450a0204a48b393fc826b25844c085ed02e63aca075c0eb02f626bc5168acf038a05cc06584010bda140471c812907522b0a075c01d014204d400e874f0306139455081750cfa19640898d1b0316063c2f9816f01d60714433418b8e0e099c017418382de04d40ba80eb038a05cc00e84010be220ec4068183066e099c1a28d57172e494c135803b80760f3c4e0418382de05d409a80eb038a00740c186c503662e5a0c1c401038a05bc2f8883b0fca05d409a867d01d60074010818323f6062c0c68787036717cc433418d82e600746ab802f0d8e03d44e389bd228a07542f68ffa83171964292808e830700743a78aa10cb2446c68d9435005d05be0e2840102de2d9c0bd94a5139622a4275926082f7028400e416f803a028409a801d035e2d5c07581c50802272c27e9262826b0074200813520c62dc4a4a883f107a1e2c8b180a1294a06344e5413581d6071400e8401295a20f48b1817b030605bc0e28401295a20fc3c58173003a135c09a80a11399060e0e28401295a20f48b1817501d600740bd840b10ce060c54785f310920c520b7c1c5080252b441e916302ea03ac0b9801d009e05ec26b8a110816219c0b78a9c82f70284a65822882eb03ac2008175061e43940bd818382e615da0bdcb7121f62c3a0bac0cb083a05d407581c5003a10040bd80a105e60a9c8908b09295a13f441e9163111905ee0c1801c82eb03ac00e81af02ea100405082f3054e4484585834525b505d600e86590e9e05cc0508fb7154247ec14785ed044103ae00e8401148a1d340758a35290606ca075ca45038a05cc00e840102ea19f4a56883b107a1f04406916302f6288c2fc868b0b5a03ac0c5830913da2f3451c418ba88a19640c1c0a100c103ae2d68a230d120bbc05082fd288a269c32c86570ca228f44618a370d8e03ac6868a3b1dc249ec940818b26c505ee0ba80cb02f652249d08191109105ee0ba8a4502e6032c2008a3902f617cc0c8863f274216dc4f6417b947229140e28401295a20fc3da8173109227b48e985b7043105d652281c502e651ec0ba4173803a0084200807b29be09d452294a10142) (q (ReplayFast.packedGroup 6 0x154399872b0e4600e400e80cb0cfa1c9c1788061008607f492583590a8a221a030c0810196015433e872700060bc403080270e6600e400e89f500c6492c1ac80930161018e02a867d004e02f400182f1019602043938061004e0a3c11a897080c3000c90b8027282601543998723004219f439a8afd0362381a010c0270006018c02a87330072007401080cb062a0bfc03e828f249608d403095771f723ec42478bd90fe2206422387d6804f021c00e4003803a021c00180cb00aa1cac3918081007e0ee4127801d03ae18cc17182850dca4eba001c0550e56007401c8003066e151403b80c717ba0cba001c055003a0204065803f000602cc05e828f00c62bbc1329039206e391c7fe90350752009a05ec10b01c2037c3b640b380420832001c0212442032c02a872b0e46020401f83b9049e00740eb866b0072100433b867d0dca080c9c792e5016644843e9958f0a92210c05e806b1bea37ac1648ad30dae000c53740bd80aa19f412c80b380aa1c8c399867d01960204127801d03ae19dc372872b007e0ee4101801115fa4b949c788c502d225c4561408180aa1ccc395872300721cdc12e4063817a018c00e808700aa18c4399872b0e4600e413282612342020403e861102060cbc343940c81030154399801d04c248c43188265017a020406280cd0a5a020c043872b0e46032c1dc8285045e075c1978d5b0af253ec2f2408180c6020402a406380aa1ccc39581dd00aa1ccc00e80c5019a14b405984bf0cfa1cac065826503ae49642da8063045d02ce02a80cd018a1ccc391867d0d12007404381b90e56032c059830b05e20a3c06081fd046a3c6c71481c90b6a3ed2060c0c5003a01543998aac80fb00e42a283590196229417f807d1f5102f602a86a100aa008419340bb8ade167ca1140ad86b21514017407d910e024a02ac01d04ca015405d807d003a021c01c854501060084065803d15b202f4357919f26e643bc70380ad230102f600e80870072031406681b90042032c06089e7229e410477782c512ce088409680f880fb007404380bb0072008403e8fc707ae2b647e1407d803a021c02a80c5019a06e401780bb017a346c00e8083007200843579373090e1d5487788af00fa1db205ec01d018a021c06681b9005e02ec02a80cb017a033c457915b07ca039401e8d0a81cb54d4a1c80710cb605a2067c01d010e02ec010803915b102f600e80870072008456c89fe8177015400e80c5010e03340dc80830072008406580bb017a033c07280e913fe40dc7239525176251d410581a5205a1d543588601206903a6017801d0106033406280390042032c07680e9025a398472f83d705920f3c72d8e57176251d410581a51caa1d5435889390e7503b610291710ab103a6017801d019a031401c896701120b2413080e720fe4ccc8c083a124022162072c02f0072032c7298e2b1f8e3ea409683d2819f149c8a788ae817b02ec00e80c5010e03340dc8039004210049f7958f0182149c8a780bd1ddd030600e808700721514a0a8bdd266502f69f792210a4e279c8a78547208220ec23f882f1a361c3c06740bb803a031404380cd0372020c01c8021019600fc39390ef0eda02ec2a281590a4e453c11d8eef046a0d9405540bb803a020c065872721de1db40628087019a06e401c8021005e346c05d84e513ce123c0ac94fb115d02ee00e80c5010e03340dc802f0106032c39390ef0eda04ec01092210072100411080bb2b1e151c41e91631016218c64789cf0bd21e641ec9079137a0ebc6bb40558ace077c01c805523aa1abc02a80bd0196039202ac567017a15b406580e9007e08bc2e380cb01d200fc02a80c081d3159c0ef40c18ae6159c06280bd0ada008400e8087019a020c01c80cb007e4954117826118f2031c2a282dd0bca22bc3668526817b03042b985670ada00740628087019a020c01c80210196077c01f91f31ab6069c05e875502aa1f0c2b681a503a21b34141815b040502f600e80c50ace15cc0ef91f3019600fc10f80cd254e02f403140c18ae6159c00e80cd018a00e401091d503be31ac8f980bd02aa018a05ec1f305cd018e2b9856d003a021c06680c500424e3c63c8203018e056c21683bd13c500e603180390d5e00e418a830f00c6092c00e80bd2802547205ec03901030c3c0108b1a8073007401c808105fe02f403180610cba077a049ca0f04d2201a040c0630cae077c01cc063004203a432c8081007212ca040c191018100e6065809301d20204010822f0072129c21680630cb2195c3a7925309820d444234039abbe0fac1c58389007103a6031803d010200740658063004208bc2c684b901d22ebcaef83eb0712361425d865504c21792074c0930042168c2534093823e0072040c0210126083404040e5807a08ba040c063003a02f40498081051e1c8c00e80cb0e560ee43148021155612e411786870b1a1b949c788c50ec5024e34e80628103018c00e80bd2235018e0318081004212e40408093003a0bfc17780e528020284895929d03ea07cc0eb90f101d20d3c49e870281d344ac0528aa311460f94a4880cd01ce0952040c09305de039402a8b9704921eec00e94012a020202072c0e501260284177801d0042032c20091a9055244843e982f1057606bc25581e904921404919883b105e015412c842d2196) (ReplayFast.packedGroup 6 0x23ac14f8146808300a4000403f915a0ea484840358272009a014c0350052002c0018083009e4bac8f4910526360fdc020823d21ce232438e803e809f00d4014800b0146000c01394cf22fa419c6878138808f2ecc2844035808e00d40ec804f028650fc02780352431013e0238003006a013c0ec80552bbe0294a6f95ef08764e3c0f994a100f6291473b805b1ede348c09688db2265016e0ec910700ab0094117404f806a000c08a8026808f004c01ac00b008e00d426d8f04806b002c0138419006a283c02380a50192020c083805b0016009c20c80870006008c1328bb304c21de4a2e89eb224253b49de40478016094c0134035804e08140ec805d0016105c20184192ace136c5a64027804e00d40b48261005100fe8be8f04806b009c0b4802900064f748f48035176645f201ad4cf0015009e0278035160e009c5a1867316821d2436e890f11de55040b489770386045c0318ac316f62ce401f8b45008e064c20a8b1d25962cda01fc035004e25dc561885711de05a40508055007e26fa023c8bd121e2d140c98b1d25962cdc2fb804709522cea031cb3f0da6124a027c027168600d458388ef2a8205a4561804f168a064c2bf8b1c804f5504031821b00fa2c7401a8b07121e25dc08b807f137e2b0c12c802680ff02845a2807f167e12bc59c803500c601f458e850503961d4c4bb8b071586571412c832b053a03ec5cc9001030a0a3a03fc07d163a02845a286bd121e25dc0e18b4108524d5409b407daa8205a403181f1006a23bc11c807d04461714365932b04b21d8c147810b01c6093203ec07d02d223bc9658035168209642178f6e80fb550410d806391de55040b4807d0afe2d04aa0803500c62b0c03e804f168a1d14177816925d62cdc2fb80d3160e2c7414e86bd25ea2cec22a807f095e10cc96a901e80ff00d4aa0816925d601f41778b1d16822b0c0278b450e8a2c1c59b85f70d7a4bd459d8455053a2ce4322935d0e3101f6aa088ef00c62b0c0b492eb166e034c01a8b07045e075c1568b1d053a01f4219825922e60abc7ff407daa8223bc0318ac3006a2c1c0eb8169055a2c7414e886d045e4bac59b80d30ea612b46e2825922e612bc0069347191a3ffc59c93d1028d018e0b488ef2a8217149758035160e2b0c03182ad163a4bdc14e807d04b22cdc069842f1ffd01f601a8b07053a2d0459b85f72a820bbc01e804f0e322d1432287450d7a2ce497a84ab1675018e561816911de55045a092eb166e17dc01a8b0700c60bbc01e804f12ee2d143a2807d27fa03ec03b8b39163a12ac35e92f5167501f65a08b450e8a2b0c0b492eb166e034c0cc8645167212ac59d88a7095e2cfa031c03500c609643b1828e80c705a447792eb1682028403b8b45163a1d1435e8ac316822cdc2fb8035160e25dc12c828f25ea03ec59d84ab167100d6477954102d200d4030c309007100d60b488ef2a8207b40308077163a0d7c01a897701422d145a18b412a122cdc2fb80d3117a243c561804716762f1c2548b39256e03ec12d406182d223bcaa081ed2a12243c4df8061163a25dca9987632a6a02d408c8b3b178e293ca0988a104be00ba030c8ef02d2018caa04035968655040b49509166e034c4778b3f158601f44df8061047200d49668b45124e0bbc28194d480fb243c59f81c72a8205a4a848b3701a607b44778b4101422d1403b8b1d2b8a1af409b40778472374c9954063847215fc9664061937e2cfc5a08b430e92243c58e953316c101565eb834f0d8e06740d480ab24de511c381404f814223bc0b4857f05de26fc4bb803f921e2c740138117160d00d605088ef02d200d410d8521011500d64778169006a02840eb91ed234615f425f403983ae07b411b403582d200d442b8e43259900d659c80a123da0444181828e804f03d419d80b4804320dc017401da53a11741b6400b80160114001808700020994130802707520e74010803520de04e485c83d7216600e400e91fb1c96354c1d24039a44a213c02794d6806b45c401c8265007a3e3401a40398016011400192d7279654042c58561004e171c8d4859d1ea100d62e180030016162c01a8261004e0e7401082650106021c35886a105ba1f6c20293330a8a417201ac0030016009c1b883a9008a099495e92d7010e043c19895010b164f2c2b0903f2352077c23585c3038212bc6b740278016011413082650006000495e8083010e05a491883690e5a05e419995328043000c450923123d2422ca8689ac8017002c02e821d0042020c083915100fe000c000808718a201748338265044e006c4f592ff02d20dc401a80271ede53b48184027844e419c00191a9224211ac942959f095e12ac95285448043020c08380030002021c628805d20ce2ecc1328261044e075c2d5817913d6128c81f94ed226615148d48d1b0cb20062005c003004239ec043808304ca098473c8e591c42000496b92bd1ce60a845d883332a661514a7683711aae005c73b800b072a2ea44fe858b1c7e02ec2bc40218006021c041826504c2396400092bd1ce60a845d8833329da00f473b401d807e1abc00192d70106075c56d809f061e1fbc068824b039a4fac7c593508007015400186a100aa000c2cd87330e56007401081d7087d00862e780038006009c040803900fa008408580df1c0d00e604080270006)))) (q (q (ReplayFast.packedGroup 6 0x224a80804d02a639345634071895a1be437980b7018e217c28c854b007a04e45a08027017a0444038815b1dee0f54785415ba91e00020acc0fd005d055e68d954d005d000e00180c880c701f40288f05004e0cc41d48e7280a7018c02941558296040406480c10326033202fc0c30202103c0604053a7960014050818700be055c03a815902b6014c0aa823307d240bc3e8415baaca4cdc1f2803680a7001402981872956056402f93cb014205740ad848f02d2099447441699fee38e4ae78bf92282137c794415b92422e147fd4159800a01f402f8157279602840c3805302fa1abc3a984af0d463a64a5582fb006e4cdc1ed892113b1017e0d0805e82af00140c3823a82ab01d43df91d522b5020e0139529006e398a009d1e9174a004a001c003010501f6001807c80cf000c0334151800609020a5c0030565050e00182cc809b000c0264069800601a209ec00307fd04de001861e826b000c1fc412980060b92093c0030755048600185d4823f000c1bd411d8006225a08dc0030459045600182ec821f000c5d140a9800602a2086c0031de5042e0018994820f000c18f4105800645ca081c0032b4d0406001954681ff000c47e40f980060b5a079c00311c503b6001839881d3000c48340e58006390a071c0031cf9038600188d081bf000c48e40d380062c62068c0030fb1033e0018286819b000c3ba40cb800621fa064c0032b81031e0019388818b000c18640c3800654e202fc00300bd030600191c6817b000c8f6408b8006022a048c003012102ee00181ce816b000c48040b3800623ea058c003120902ae00188e4814f000c48540a5800623da051c00311f1027e00189108127000c489408d8006246a043c00311fd0196001890880b7000c47040578006235a027c003122901060018918806f000c2174035800610c2019c003123d00a600189028047000c48b4013914200d2005c003095e10d2001c0130016000c02d4013800600a40118b408007000c0098143202d002e005801309b6101c020400baa860102001c0031e0a0102001c0370052004c00180330016015c027400b8066002c01481cd009e004c00191150b8606d2027c003006600a400995648067002ca9a8c73236603cc12c400b8052073402080130006002c25784ad010e00cc96b92bd108a555403883668017002c8d480378052000c84a403382da16fa018c0a3012602340278013211a017c0328bb3013e01f401b822b2b16163401880330aaa12bc8d4811d050650d4455409f802601941158093009e017c01b80a522e6028c947908d2b162ecc10381ab013e0424235409f802642345d9805f014645cc032804f006e024c11582070356562c006809f095a46a2051c013011a027c051804f00ca08ac2a58ff107ae3fda051c093009e004c846805f006e01941158a691766028c7d58fd30156029c052958d08e2027c257846a8157013c009807d0026017c01b80a3009e02947e6908d1f563f4c347808d006200cc2a985551fa246a414186df0e022dd2052d3a90119028e1cd8093809e004c03e80a5002642345348bb30126029c027805f006200cc2568259014612bc0e593b7078214e40a78b150e1650ba051cbb3002642345348093014e028a052c013211a29a45d98093014e028404f80a384b212bc039409f8026013c03e40938026013c03e8013011a013c846953502a1023600980650456017c01b81391682013c000908d011a54d44eb408d80260194115805f006e04e45a0804f000242345348bb3014e09644eb404f8026017c01b80650456009c09c801317664c3c009908d00be00cc8b98bb3061a570402780a102160bb407a828f132a22e4ad3404f8026423403295c1061a100402f917314d22eccaa3808d0a9615541e08093132a1dd404f91c7095e4d1c256804f10fd027e0c984a50566053417640938026570418680310066011494e81ab1172048444e953b2b4e471c33588f102321d0c32081f725c50236009908d00be00cc5d995392b1e023494e88b909710236009830d008a2654a3f877481070bb443f82b301fa17f2040c013271501fe72f807f01020f5c72d408180064e9a03fce5f07aa396203ec923020101460018434800b001402840679cfa08ea003d337000e5592031c0051c8609940129107000a23ca012c265000a00945298e7d20810096132802500ce076410e8d89000a19e2012c265000a0244002826503b200940c3806300ea08ea031c265000a0232012c92b00f62aa413a948d2941001600180130082018c95e92d704ca0014012813d039a31cc03e81f9224101f603e909480c7000c00992bd000a4b5c09e81cd04ca0094a1a807f008231cc0f081d91256049c3dd856703da07cc3638bdd189a006c03a8063216202e4623407f84ca0014009800325ae30a203ec07b21c22912031d4cf0081002e001800b00522782005c05b001600a4009800300ad002e005805b0b8600a40098003036a016c0cf95011171002e02d91150cfa016c0058083010e029ca0594c30b1210647828013095e12b422e8bd11dce2d5a02dc0290047004c00195648027004c0058029000603240618c5100462ecc8c0945d212a096420c91208083000c020402d805a3e5483d402da0f60f5c016800320ee01d47bb8fc5000610d42ea853d004d015622b842c809f) (q (ReplayFast.packedGroup 6 0x740dd8494803b118c4b3803f016619c433a8ad115620c2400e8ac303da04c4537404f959e02dc56987450a22053c4b3803f0bee02cc26e83af2152204c0fd86710cea2b445588061158603241a5404d807e2b3c0598acd00b22b0a024c03f07b612f400c403f807e008425794b280430084561403f807e2b12020c5b30e920104439888b0d2d01063bd8791017e065c986403f959e2b4456185b30166259c63d85d9009629bc558950901a2173c10b403b886e112499e8ac8803302cc5658acf158a328c406883b19762b3440b877b101e20c440591630762108401d8ad3016e26bc04881bf09ea05040a9816b143603440648337003100ee2f484f307b100a603a8bac8043008403e4015804600545684023816612a45648967159e01244fa8023158a2b0c63d85d914de5424558402392ce12a456480b3100a2b0a010c0b30042012c4b3402181922b3c566802101e60e440118ac500a24c6c1bb83ad0b5a00c473b402381e62b3401083910a9202cc8f8884080431d2c3a38ad1002a2b4a00cc6c704ed005605080050027006400a8227002a00640098709002e3e3405091fb1aae1b0c3638309089a1d3c95f86d500424c7c05d80511e0a118c25580790046385404c8e89066219347394021802a00640098709002e3e3405091fb1aae1b0c363874f257e0c2431a84ad0a96153c99d80790041006600a80130031008ea998178802b004c384801500ba02842578113095a003c009854b0002008c72986b51aae55940578b388047017408980ff009a02d40408dee802b003c03e4013807a50d4009874f0e0e50d43a780130cae194424e86af0046077c0f0803102ae1964050872d0d8e1b14014801500764cec41a84ad00d61f4c12c82a909fa00fa01dc72d0e9e1b1c3578657286a004c328849d014219640ab803103be078401186c50052005439a814704b2051c3638bf5045e36140394029897e117c00181088047196416f401380261bfc32c80a1022600bc05086591a35004e328865702d2004c686850f2b0a01c2009c023005202845b6801302ae03ec328865702d2181468685f30dfe139432c863d00760ceca6780410a8620fc41d878b10562094406882f026611e421b804f15362a1453f8a9105a633741d78377132e4f6c54b81711529013e21b8543107620340898095009e0a2c00180cd169a0f8c9408377075e4f6c4cb91e0809f0254a2d85428083195c32881691a1a004c050815709ca17cc3028029004600eca678b6d01f61bfc0b280c3264e2a6408687710ee61f048b1826d02ce08c42a8403b96da27444e481150a8620ec406803b1395008e01480130ca2195c0b486051a1a17cc2728157014218f402d8b6d01f6010404694cf026e028c04f874d0a86520c04e883f107601949df8825101a0ddc23c83e1086e0ebc4cb93db009e008a014c0570026194432b81691a1a055c014850f026a021c07e816c810f194432b86051a1a1ccc37f84e50142253c4a0894912960a2c94c83b112862ef406b823103c6175c8dc81a70d5e0baa014c6510cae05a430284e5014200a44a6894f0eee2502014c981037e194432b81691a1a026c30284e502b5004e4b38013014226ba009c0a10cb2044c328865702d2181468685f309ca055c07b81bd0026021c052809d00522b740588543107620341f083af006a549a014c0870a1e561401480e90762152c7764013837a055c07b86510cae05a43028d0d09ca004c287816f012a05cc145813f15ce0504074879b0d6504fe32b865102d23434302815701ee143c0b781730de61bfc272828b02be054c3b887730f82458c8c686b3046204ec09f8333157d05ce575815f15f1004e56786570ca205a468681570142196430286ff15ba03dc27280c900262ba453c932702e61dc40a941738f822034413882f231a3374118837726664cfc2eb8af727b605c457940138e9a004a0b7ca7702be29ca0b6c97900ae057c4be415b92fe015c4b2874d02b505a6379873682af055c39b86590ca2195c6868605019605a40498b4712f62ce41a5890c82d31964328865716ae2d543a68605019602840498d1b12f6060459c415ba31e151a0abc0a10cb21b1c37a811302ad054e0df82ce8023004414040df801e037a05cc0b9019d04e6af991a4815f118c057411f801e047a093ce89074a0b2caac41118ae64754a8840e1abba009a06ac0c902021904060404f8872013a05acb57084e02d2040d245084e0382039c2471176342c15c8de080d7231403940158d0a00540ef81f524a9004e44781950a81003e067800f0d6a07640358261002501ae013800f01a2017435786b503b20a5c04080a1021e191416a806a81030a5c013800f01a2017435786b50226020450789a101fa0e941218df5024e183c7378efe8103009c02195e701aa0e7c7378110801f485c8b892a703b24c948b881390f76043c953867d001e076404080d100ba034c15882971a76004c013825f0c7104e68b892a70f4209f490182008223091c1618df4811301fc10a802c8103487c00a819a80e301c4357807100a602dc0408519017a0444048850f0ea20aeca7895fb0e621b0c2a586b5004302240108eff1cfe0ea4a994089853639cca99897b0096024a038c5190a1e02dc05e8071095a116c04081110122047415d875129e2005c00c86fd288a) (ReplayFast.packedGroup 6 0x4c00b8265061e00843af9524804301d48a881008037303c79e40138042021400b800f00060984132802b002647a4008855d0036497c26a94cf006a011418e804700760052023cb4f16e600cc5b483b105a5011628a84512b7d00ee77c84ff067a17a458f80a7216a0b4c28a83b11649004e0648013020100ae0108017001e075c001826104ca02a4999836b02c6053401f9277239215e4015851b2af100ae01580310b86018a015c0c901520354a8a847f01d64f2c11380628043005c132808b0a8a308c07c40178042007411d801700f9008600182650152008403e40238312044486d40218a3612bc0e583f30476453c254811080270cf40a5400f801e033c90b800304c20994054801322e20344010848f015200c406791e9004e4fe4093402181de228c8a09005184647aa009c013001e485c13280a922e2034438c8199025e0afc83f860f141e01740444013801e034400780df0c82043a007d21704ca000c007801304ca000c90b800f003e0f540008021010a0b62010c08b0a3601f200cc0751762007498e851502fe2eac8a780e70fd615cc87782b68027143403e400f8152123c018801f08c602a4007823b044a0f5c00e8933143a0f6c02a400f89de01f2006d45503b6079c38c400384c20994054800f001a000c0429217014249fc1b595d50c5a004c44e801923d200ec6da40198202052c06580c9019a0cf414e802f08da401a009d5d50c5a49fc6358db50202052c08d80c9067a00ba001c00d001e163413082650152022c05e80190046004c010802b0cca18a4315800306fe02e48f4900503da00ee10e821f0105000e3838669000500ae90b800e804749fc3e4854480330074007858d04c209940bc88af0a960062006c00d00f90066295852303d61bcc01a80bd018e524400c829f0c5a3434341400d801e00f40068265015200c459c9565266e152c090823a8043004c2c68020801b005c132800f0152042401184ad2b7200341f980bc8047003c132858d178202848e88751210602f439840178a9600041ea801e801f003c03e800f003e02a400b81e507aa000200bc0170142003c00f8b57025210840228000802f005c1328261001e008c015826504c2003c00b8023003a14a41a1910080471c24a7880bd003a54c46278a930a9613945ab8b550eee024a00bc00f04c2099405480230e1253c400b80bd01160074a98803b00a2313a01dd1d903ca57bc03440238152003c13289db04c2151499f93330a5211d2007c26104ca02a4007802303ae00ec02680491a36011c01780ad0022050c2bf8c83043e34bc1994049809a02a41328261001e008c02b80110092346c39680ad19061f7202bc0a902790136054826504c2003c01194f1002604f4024c27b1a36086c0f691a9051d00ee01d8013007653c4065827b1a36292c10d828e8077346c9ef802e8047003c05480df052e0344321819901fa26844e5829300b5003e05080a9001e032c08d8101079a0322007c049001e008c0bb81d70076098413291e9007e4fe4050804d009f0dc4013404d8f8a0c4c8384049814200ec1308265015212ec1f98049009a075c011813d02ee47a4014803f0546549c3e2847702720f3c851404d8152033c02e80d3062a047c014903f033204b473d4049897601162a58022807f058c03b927703e215e201dc03b04ca02a402280a1002600fc06481150c160302023c0c901f2056408a404580760984054841f23d2040406482b1018900fe1308265014253c405e953080772d5c13080cb23d203b2011c2650e1202a401194ab005709145ad402384ca1c2413080a90046009c13282610152021406e802b023647a413c8037008d00ae3848eef03320fbc0808f4502c1008e3ea808e8043469c3324009877652840048274803f00c471c8021003e3fdc01e80a92ae1007e010802308c6007c05480e51d6655c40a48f5f08da50d42a584a103a63fb401a8fd101e253fc1ed802b1fb63e941c1806d01b21d6a011c463189e08cc0548eb32ae20074236858d01423fb431684c909024fb49e34021803e011401080230002313c11983a70152039403a811d1d6616f400e8bb11f8e3edc0ae80a102ee0ccc9e58ff7233621dc7fd95cf0ff60b2c4518785224e3fb2011c07d006e17741ed81a307ca02a44ec85bd27963eda010c045004201f401b85dd0a960f6c0d1807507ca019c045954b13b20994050803d048a2632010c001189e08cc1d3801d1e0a146c4c3401d80ea022a00cc5ff0bc9005656194b1016600744d7803f07b62b3c2fb8415012e0064010801515a64b842e88123145a29bc55d80052829007601f83db01662b3c20a801d158e02845698049004612bc56680350bd213fc85a402395a2012401d801d00462b1a024c01d158e00fc1ed8515003100ee0598acf007e10544b38acd292a20fc4158125075e007456383db0032053c01d84dc803b008401f83db0032007456484ad0a22053c05b801d1592118c4b38acf007e17dc059809715a2198c5618c7b0bb2012c30e8a6f156209d4a0b8b91256e228c981810508cd00760598967038600fc56785f7012e013405b8ad30e8a01244fa801d052228b2024cacf016e2b4c3a280b312ce070c01f87ed1585007602680b715a60124565849108c6178c55d86bd06be2b3c3a28967023200fc2fb804f086e))) (q (ReplayFast.packedGroup 5 0x31ec2ec8427153e2c4c02082ef070e56bca848b4f06962d8a008c0a1130900060508b45000202844c280a1009600ca000c00f0062000400984ad0a9638d4008847308ca09ba009c4af01422d6a008ce3b08e24a8a007c0a10202043c1dd800f23d24bac02781ef16b6098c2ae400f814200cc5b98101021e0eec5a7800f09ca14445b4801319462c4c40781ed106201dc92e8b2c801f02844c28101021e0eec00787230e421c943a98b7526562cb400b8b5b00262c4c0f692d904f609fc06d80150cc6004495b8652802f0d7c3a080a100662d3c5b985f7002e2da465186bf102607ec33884a916c5005e3348725029e011425f40138142261408b836116e600cc21081c30202043c1dd8b4f0bee025c009851116d20ec421e813b028a2cb41a6823903ae00fa009c0a116e62614019800f0ea62dd42ec8026802300540508101021e0eec5ba830f0c8654245ad80110e4a4bc4029855c8023146c007c1cb006e155a000c001074e0dbc00040098012009a006c0a1012100160028007a79600947294005801600c48e582cb22b200c400291a30aca001a005c01f0006038c16d400384ca000c0058013002e146400582650026485c13080a1018e24ec05e800f0022031c05e80a903be45c42b2856903fe0ad4021800d141e267c05589fb269a27ba00bd2170e11004e008800b0142000c00e80130a3208ea009c2650006002c00881d701420074045806f00a20004a6787b329ee3432008c00b0142098413280a9017a031c49d800f018a032408a814b01ea17f2007c00b00060984a9892270fbd002e00b800f0006118c132801300161004008801902a24ef200cd3cb0436089c016807f07aa006a008c00b000612bc782400b84ca004c00b800f0006118c010801100324f2c10d8227005a01fc607800b1e6d0046009800f0006098413291e90022008c00e8ba502f1008e0018265010a12bcab4925f006a011415140198152000c1328013005e005c13080c9018a03d40118115019a042c0429525277a27fc5d88019263a2e640a54023801e099400b8261187a032433e80a9005e000c07a811524e2087410f84ab01c100860098017001e075c001826104ca02a401080230072032406a81032a4a00a481c91d5229d008e017846305de4f2c10d8227005a0aac03f80c50036032407a812b022a017c28d81cb1a7e12a40114021861e0084009801704c20994015803b0bd225cca9289ff00ea00745d68bb1263a055201dd1a9206d00ae009800304ca46a401440218026000c1328021061e1d7c014d52513fe145400e4021801e00a410d80208053004c00b826502021d7c01495248043) (q (ReplayFast.packedGroup 2 0x3c8d980030002002c00287128027000c05480070002005435780051471001e00a80130152001a009c0a9002a000c01880011472004ca1a8004802745648e582c52aed001e01e80068023041c15e8a44801f02dc001809080030944048807b003e17bc03d807d014200045ba8011001e02845b98033168a) (ReplayFast.packedGroup 0 0x6000400680088003000c054800705de000400a80130022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35309 : (runProg 6 (evenMask 217) (s35309,get4 s35309 0) p35309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h70 h76 h82 h88 h90 h96 h98 h100 h102 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7574,(R u1 Z3 1)⟩,⟨(R Z967 u81 81),(R (R Z5247 u32 32) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z275 70),Z3859,Z7769,(R u70 Z275 70)⟩,⟨Z1183,Z5439,Z1183,Z1183⟩,⟨Z2168,Z6263,Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z6878,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z482,(R Z4819 u90 90),Z482,Z482⟩,⟨Z1410,(R (R Z5585 u90 90) u120 120),Z1410,Z1410⟩,⟨(R u38 Z2363 38),(R Z6400 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3224 u118 118),(R Z7161 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u70 Z714 70),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1787 u33 33),(R Z5770 u100 100),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6594 u118 118),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3417,Z7462,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3704,Z7617,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1004,Z5315,Z1004,Z1004⟩,⟨(R u38 Z2046 38),(R Z6023 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2912,Z6786,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R Z7801 u118 118),(R u79 Z331 79)⟩,⟨Z1256,(R Z5466 u100 100),Z1256,Z1256⟩,⟨(R u108 Z2224 108),(R Z6294 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),(R Z7082 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4863 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R (R Z5656 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2395 u102 102),(R Z6444 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7313 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5062 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1825,Z5817,Z1825,Z1825⟩,⟨(R u113 Z2632 113),(R Z6623 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7497 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7663,(R u65 Z130 65)⟩,⟨Z1058,(R (R Z5368 u32 32) u96 96),Z1058,Z1058⟩,⟨(R Z2105 u33 33),Z6124,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2978,Z6815,Z2978,Z2978⟩⟩,⟨⟨(R Z379 u6 6),(R (R Z4524 u32 32) u96 96),Z7841,(R Z379 u6 6)⟩,⟨Z1295,(R Z5531 u90 90),Z1295,Z1295⟩,⟨Z2303,(R Z6342 u118 118),Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z7107,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4906 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1509,Z1509⟩,⟨(R Z2475 u44 44),Z6482,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3264,(R Z7375 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5140 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z5849,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2671,Z6663,Z2671,Z2671⟩,⟨Z3536,(R Z7516 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3814,Z7702,(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 (R u70 Z1108 70) 82),Z5408,(R u82 (R u70 Z1108 70) 82),(R u82 (R u70 Z1108 70) 82)⟩,⟨Z2135,(R Z6163 u118 118),Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z6838,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4757 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R (R Z5550 u90 90) u100 100),Z1381,Z1381⟩,⟨Z2345,(R Z6374 u88 88),Z2345,Z2345⟩,⟨Z3195,Z7127,Z3195,Z3195⟩⟩,⟨⟨Z683,(R (R (R Z4941 u32 32) u76 76) u96 96),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5741 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6522,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7415,Z3324,Z3324⟩⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R Z5175 u120 120),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨Z2001,Z5959,Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z6704 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3581,(R Z7548 u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7585,(R u1 Z9 1)⟩,⟨Z976,(R (R Z5262 u32 32) u96 96),Z976,Z976⟩,⟨(R u38 Z2034 38),Z5999,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2855 u120 120),Z6768,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u70 (R Z294 u66 66) 70),Z3863,Z7779,(R u70 (R Z294 u66 66) 70)⟩,⟨Z1189,Z5450,Z1189,Z1189⟩,⟨(R u108 Z2175 108),Z6271,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3071,Z6882,Z3071,Z3071⟩⟩,⟨⟨Z492,(R (R Z4827 u32 32) u96 96),Z492,Z492⟩,⟨Z1429,(R (R Z5601 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2367,Z6408,Z2367,Z2367⟩,⟨(R Z3228 u118 118),Z7169,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z720,(R (R Z5016 u76 76) u100 100),Z720,Z720⟩,⟨Z1808,(R Z5774 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6600,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,Z7467,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,Z7631,(R u1 Z91 1)⟩,⟨(R u82 Z1011 82),Z5326,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2050,Z6028,Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R Z6794 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7813 u118 118),(R u79 Z341 79)⟩,⟨Z1274,Z5502,Z1274,Z1274⟩,⟨(R u108 Z2269 108),Z6306,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3110,(R Z7087 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z567,Z4879,Z567,Z567⟩,⟨Z1490,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1490,Z1490⟩,⟨(R Z2399 u102 102),Z6452,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5081,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1834 34),(R Z5825 u120 120),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2636 113),Z6631,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7501 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7669,Z158⟩,⟨(R Z1071 u81 81),(R (R Z5372 u32 32) u96 96),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2110,Z6139,Z2110,Z2110⟩,⟨Z2988,Z6820,Z2988,Z2988⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4540 u32 32) u96 96),(R Z7852 u118 118),(R u70 Z390 70)⟩,⟨Z1304,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1304,Z1304⟩,⟨Z2326,Z6348,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z7112,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4913 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,(R (R Z5727 u32 32) u96 96),Z1519,Z1519⟩,⟨(R Z2479 u44 44),Z6490,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),Z7392,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5144 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z5857 u120 120),Z1923,Z1923⟩,⟨(R Z2695 u120 120),Z6671,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3547,(R Z7521 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3827,Z7709,(R u1 Z206 1)⟩,⟨Z1130,(R Z5416 u120 120),Z1130,Z1130⟩,⟨Z2143,Z6234,Z2143,Z2143⟩,⟨(R Z3017 u90 90),(R Z6854 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4781 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5562 u90 90),Z1390,Z1390⟩,⟨Z2351,(R Z6379 u88 88),Z2351,Z2351⟩,⟨Z3199,(R Z7143 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z694,(R (R (R Z4969 u76 76) u90 90) u100 100),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5746 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6530,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7423,Z3352,Z3352⟩⟩,⟨⟨Z940,(R Z5187 u120 120),Z940,Z940⟩,⟨Z2007,Z5968,Z2007,Z2007⟩,⟨(R u38 Z2767 38),(R Z6711 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3593,(R Z7553 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z7604,(R u65 Z25 65)⟩,⟨Z987,(R (R Z5266 u32 32) u96 96),Z987,Z987⟩,⟨Z2038,Z6007,Z2038,Z2038⟩,⟨Z2874,Z6776,Z2874,Z2874⟩⟩,⟨⟨(R (R u70 (R Z299 u66 66) 70) u102 102),Z3873,Z7791,(R (R u70 (R Z299 u66 66) 70) u102 102)⟩,⟨Z1198,(R (R Z5456 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2189,Z6282,Z2189,Z2189⟩,⟨Z3093,Z7061,Z3093,Z3093⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z4851 u32 32) u96 96),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5606 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2378,Z6422,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z7293 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5033 u76 76) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z5778 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2595 49),Z6608,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3439,Z7478,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7636,(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5337 u90 90) u120 120),Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u120 120),Z6110,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2952 113),(R Z6799 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R (R Z4328 u32 32) u96 96),(R Z7821 u118 118),Z349⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5510 u32 32) u90 90) u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6318,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3114 108),(R Z7092 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4888,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1496,(R (R Z5669 u100 100) u120 120),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6462,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7331,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5105 u90 90) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),Z5833,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2656,Z6643,Z2656,Z2656⟩,⟨Z3505,(R Z7506 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z163,Z3774,Z7674,Z163⟩,⟨Z1076,(R Z5381 u100 100),Z1076,Z1076⟩,⟨Z2116,Z6146,Z2116,Z2116⟩,⟨Z2992,(R Z6827 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z404 u88 88),(R Z4733 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1314 u18 18),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2330,(R Z6356 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z7117,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4923 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R (R Z5732 u32 32) u96 96),Z1536,Z1536⟩,⟨Z2494,Z6499,Z2494,Z2494⟩,⟨(R u127 Z3293 127),(R Z7397 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5149 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1932 38),Z5868,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6695 u118 118),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3561,(R (R Z7537 u88 88) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3831,(R Z7716 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1167,(R (R Z5421 u90 90) u100 100),Z1167,Z1167⟩,⟨(R u34 Z2153 34),Z6242,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3024 63),Z6860,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4795,Z455,Z455⟩,⟨Z1396,(R (R Z5569 u90 90) u120 120),Z1396,Z1396⟩,⟨Z2355,(R Z6388 u88 88),Z2355,Z2355⟩,⟨Z3203,Z7149,Z3203,Z3203⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2532 113),Z6575,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z7436,Z3392,Z3392⟩⟩,⟨⟨Z950,(R (R Z5211 u32 32) u96 96),Z950,Z950⟩,⟨Z2015,(R Z5974 u88 88),Z2015,Z2015⟩,⟨Z2775,Z6736,Z2775,Z2775⟩,⟨Z3632,(R Z7561 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,Z7611,(R u65 Z32 65)⟩,⟨(R Z996 u18 18),Z5297,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u38 Z2042 38),Z6016,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2882,Z6781,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z315 15),Z3879,Z7795,(R u15 Z315 15)⟩,⟨(R Z1208 u32 32),(R (R Z5460 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2217 108),(R Z6287 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),Z7067,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4855 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5614 u100 100) u120 120),Z1452,Z1452⟩,⟨Z2386,Z6435,Z2386,Z2386⟩,⟨(R u63 Z3239 63),(R Z7307 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5051 u76 76) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1819 34),(R Z5782 u100 100),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2621 113),Z6618,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R Z7490 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7642,(R u65 Z126 65)⟩,⟨Z1051,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1051,Z1051⟩,⟨Z2084,(R Z6116 u88 88),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4428 u32 32) u96 96),(R Z7830 u118 118),(R Z375 u6 6)⟩,⟨Z1289,(R Z5520 u90 90),Z1289,Z1289⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6334,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3124,Z7096,Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),Z4894,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1505,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6470,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7349,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5114 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1891,Z5841,Z1891,Z1891⟩,⟨Z2667,Z6652,Z2667,Z2667⟩,⟨Z3519,(R Z7511 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z167,Z3799,(R Z7685 u118 118),Z167⟩,⟨Z1091,Z5397,Z1091,Z1091⟩,⟨Z2130,Z6156,Z2130,Z2130⟩,⟨Z3003,Z6832,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z414 1),(R Z4743 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z5545 u90 90) u100 100),Z1366,Z1366⟩,⟨Z2341,(R Z6367 u88 88),Z2341,Z2341⟩,⟨Z3184,Z7122,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z660 79),(R Z4931 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5736 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6507,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7404 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R Z5154 u100 100) u120 120),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z5898 u88 88),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u49 Z2719 49),Z6700,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7543 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3848,(R Z7728 u118 118),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5427 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2159 u44 44),Z6250,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6867 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z473,(R (R Z4802 u32 32) u96 96),Z473,Z473⟩,⟨Z1403,(R (R Z5578 u90 90) u120 120),Z1403,Z1403⟩,⟨(R u38 Z2359 38),(R (R Z6395 u88 88) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3215,(R Z7156 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1770,(R Z5764 u100 100),Z1770,Z1770⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6586,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3397,(R Z7442 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z960,(R Z5228 u90 90),Z960,Z960⟩,⟨Z2025,Z5980,Z2025,Z2025⟩,⟨(R u63 Z2815 63),Z6742,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R Z7565 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7577,(R u1 Z5 1)⟩,⟨(R Z969 u81 81),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z2031 38),Z5994,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2849 127),Z6764,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z276 70),Z3860,Z7772,(R u70 Z276 70)⟩,⟨Z1185,Z5442,Z1185,Z1185⟩,⟨Z2169,Z6264,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R Z6879 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z483,(R Z4821 u90 90),Z483,Z483⟩,⟨Z1414,(R (R Z5587 u32 32) u96 96),Z1414,Z1414⟩,⟨Z2364,Z6402,Z2364,Z2364⟩,⟨(R Z3225 u118 118),Z7162,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1788 u33 33),(R (R Z5771 u100 100) u120 120),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2546 49),(R Z6595 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z7464,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7622,Z88⟩,⟨Z1005,(R (R Z5316 u32 32) u96 96),Z1005,Z1005⟩,⟨Z2047,(R Z6024 u118 118),Z2047,Z2047⟩,⟨(R u49 Z2920 49),Z6790,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7802,(R u79 Z334 79)⟩,⟨Z1259,(R (R Z5470 u100 100) u120 120),Z1259,Z1259⟩,⟨(R u108 Z2225 108),(R Z6296 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3107 108),(R Z7083 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4864 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R (R Z5657 u32 32) u96 96),Z1480,Z1480⟩,⟨(R Z2396 u102 102),Z6446,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),(R Z7314 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5070 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,Z5819,Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z6624 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7498 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z7664,Z139⟩,⟨Z1063,(R (R Z5369 u32 32) u96 96),Z1063,Z1063⟩,⟨(R Z2107 u33 33),Z6126,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2981,(R Z6816 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4528 u32 32) u96 96),(R Z7849 u118 118),(R u70 Z380 70)⟩,⟨Z1298,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1298,Z1298⟩,⟨Z2304,(R Z6343 u118 118),Z2304,Z2304⟩,⟨(R u127 Z3152 127),Z7109,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4909 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1510,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1510,Z1510⟩,⟨(R Z2476 u44 44),Z6483,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3265 63),Z7380,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5141 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R Z5851 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2682,(R Z6667 u118 118),Z2682,Z2682⟩,⟨Z3538,(R Z7518 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z3820,(R Z7703 u118 118),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R u70 Z1110 70),Z5411,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2136,(R Z6164 u118 118),Z2136,Z2136⟩,⟨(R Z3014 u90 90),Z6849,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5559 u90 90),Z1382,Z1382⟩,⟨Z2347,(R Z6375 u88 88),Z2347,Z2347⟩,⟨Z3196,Z7138,Z3196,Z3196⟩⟩,⟨⟨Z690,(R Z4945 u76 76),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5742 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6526 u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3327,Z7416,Z3327,Z3327⟩⟩,⟨⟨Z917,Z5177,Z917,Z917⟩,⟨Z2002,Z5960,Z2002,Z2002⟩,⟨(R u113 Z2745 113),Z6706,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R Z7549 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7586 u118 118),(R u1 Z12 1)⟩,⟨Z977,(R (R Z5263 u32 32) u96 96),Z977,Z977⟩,⟨Z2035,Z6000,Z2035,Z2035⟩,⟨Z2860,Z6771,Z2860,Z2860⟩⟩,⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),Z3864,(R Z7780 u118 118),(R (R u70 (R Z295 u66 66) 70) u102 102)⟩,⟨Z1192,(R Z5451 u120 120),Z1192,Z1192⟩,⟨(R u108 Z2178 108),Z6272,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3075,(R Z6883 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R (R Z4838 u32 32) u96 96),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5603 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z6414,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3229 u118 118),(R Z7170 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z5775 u100 100),Z1809,Z1809⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6603,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3434,Z7470,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7632 u118 118),(R u1 Z92 1)⟩,⟨(R u82 Z1012 82),(R Z5328 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2065,Z6106,Z2065,Z2065⟩,⟨(R u113 Z2943 113),(R Z6795 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4148 u32 32) u96 96),Z7816,(R u79 Z343 79)⟩,⟨Z1277,(R Z5503 u120 120),Z1277,Z1277⟩,⟨(R u108 Z2271 108),Z6308,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3111 108),(R Z7088 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z576,(R Z4880 u120 120),Z576,Z576⟩,⟨Z1492,(R (R Z5661 u32 32) u96 96),Z1492,Z1492⟩,⟨(R Z2400 u102 102),Z6458,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7319 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5091 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1837,Z5826,Z1837,Z1837⟩,⟨Z2645,Z6632,Z2645,Z2645⟩,⟨Z3498,(R Z7503 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3767,Z7670,Z159⟩,⟨(R Z1072 u81 81),(R Z5375 u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2112,Z6140,Z2112,Z2112⟩,⟨Z2989,Z6822,Z2989,Z2989⟩⟩,⟨⟨(R u70 Z392 70),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1307,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2327,(R Z6350 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z7114,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4916 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R (R Z5728 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u108 Z2491 108),Z6491,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3270 63),(R Z7393 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5863 u120 120),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6672,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3551,(R Z7532 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3828,(R Z7710 u118 118),(R u1 Z212 1)⟩,⟨Z1148,(R Z5418 u90 90),Z1148,Z1148⟩,⟨(R u34 Z2144 34),Z6236,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3018,Z6855,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4786,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5563 u90 90) u120 120),Z1392,Z1392⟩,⟨Z2352,(R Z6380 u88 88),Z2352,Z2352⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4975 u76 76) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z6532,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,Z7426,Z3355,Z3355⟩⟩,⟨⟨Z941,Z5189,Z941,Z941⟩,⟨Z2009,Z5970,Z2009,Z2009⟩,⟨Z2768,(R Z6712 u118 118),Z2768,Z2768⟩,⟨Z3595,(R Z7554 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7608,(R u65 Z27 65)⟩,⟨Z988,(R (R Z5267 u32 32) u96 96),Z988,Z988⟩,⟨Z2039,Z6008,Z2039,Z2039⟩,⟨Z2875,(R Z6777 u118 118),Z2875,Z2875⟩⟩,⟨⟨Z300,Z3874,(R Z7792 u118 118),Z300⟩,⟨Z1201,(R (R Z5457 u32 32) u96 96),Z1201,Z1201⟩,⟨(R Z2211 u44 44),Z6283,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3094 u44 44),Z7062,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R (R Z4852 u32 32) u96 96),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2380,Z6423,Z2380,Z2380⟩,⟨(R u63 Z3235 63),Z7299,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5038 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R Z5779 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6615,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3445,(R Z7486 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,Z7639,(R u65 Z116 65)⟩,⟨Z1025,(R Z5339 u90 90),Z1025,Z1025⟩,⟨(R (R Z2081 u100 100) u120 120),Z6111,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2953 113),(R Z6800 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R (R (R Z4377 u32 32) u90 90) u96 96),Z7827,Z353⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5514 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6319,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3116 108),(R (R Z7093 u88 88) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4890,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1497,Z5704,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7332,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5108 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1874 38),Z5834,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2664,(R Z6647 u118 118),Z2664,Z2664⟩,⟨Z3506,(R Z7508 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z164,Z3793,Z7677,Z164⟩,⟨Z1078,Z5390,Z1078,Z1078⟩,⟨Z2121,Z6147,Z2121,Z2121⟩,⟨Z2994,Z6828,Z2994,Z2994⟩⟩,⟨⟨Z406,(R Z4735 u76 76),Z406,Z406⟩,⟨Z1341,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2338,(R Z6358 u88 88),Z2338,Z2338⟩,⟨Z3175,Z7119,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1546,(R (R Z5733 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u108 Z2497 108),Z6500,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3296 127),(R Z7399 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5870 u120 120),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2700,(R Z6696 u118 118),Z2700,Z2700⟩,⟨Z3564,(R Z7538 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3832,Z7717,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1168,(R Z5423 u90 90),Z1168,Z1168⟩,⟨(R u34 Z2154 34),Z6244,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3025 63),(R Z6861 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4796 u120 120),Z459,Z459⟩,⟨Z1397,(R Z5573 u90 90),Z1397,Z1397⟩,⟨(R u38 Z2356 38),(R Z6390 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,(R Z7150 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z704,(R (R Z4988 u76 76) u120 120),Z704,Z704⟩,⟨(R u38 (R u34 Z1724 34) 38),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u113 Z2534 113),Z6576,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z7437,Z3393,Z3393⟩⟩,⟨⟨Z951,Z5216,Z951,Z951⟩,⟨Z2016,(R Z5975 u88 88),Z2016,Z2016⟩,⟨Z2806,Z6737,Z2806,Z2806⟩,⟨Z3633,(R (R Z7562 u88 88) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3699,Z7614,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u82 Z998 82),Z5303,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z2043 38),Z6018,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2883,Z6782,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R Z7796 u118 118),(R u15 Z318 15)⟩,⟨Z1235,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1235,Z1235⟩,⟨(R u108 Z2218 108),(R Z6288 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3099,Z7071,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5650 u120 120),Z1470,Z1470⟩,⟨Z2387,Z6436,Z2387,Z2387⟩,⟨(R u63 Z3241 63),(R Z7308 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5054 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u34 Z1821 34),(R (R Z5783 u100 100) u120 120),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2622 113),Z6619,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7492 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7653,(R u65 Z127 65)⟩,⟨Z1052,(R (R Z5365 u32 32) u96 96),Z1052,Z1052⟩,⟨Z2095,Z6118,Z2095,Z2095⟩,⟨Z2961,(R Z6805 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z376 u6 6),(R (R Z4472 u32 32) u96 96),Z7831,(R Z376 u6 6)⟩,⟨Z1291,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1291,Z1291⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6336,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3127 63),Z7100,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4895 u120 120),Z618,Z618⟩,⟨Z1506,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6472,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z7350,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,(R (R Z5116 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1897 u33 33),Z5843,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2668,Z6659,Z2668,Z2668⟩,⟨Z3521,(R Z7513 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z173,Z3800,(R Z7687 u118 118),Z173⟩,⟨(R (R Z1097 u6 6) u18 18),Z5398,(R (R Z1097 u6 6) u18 18),(R (R Z1097 u6 6) u18 18)⟩,⟨Z2131,Z6158,Z2131,Z2131⟩,⟨Z3005,Z6835,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z415 1),(R Z4744 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z5546 u90 90) u100 100),Z1369,Z1369⟩,⟨Z2342,(R Z6368 u88 88),Z2342,Z2342⟩,⟨Z3188,Z7124,Z3188,Z3188⟩⟩,⟨⟨Z669,(R (R Z4934 u76 76) u120 120),Z669,Z669⟩,⟨(R Z1551 u90 90),(R (R Z5737 u32 32) u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2511 49),Z6512,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z7407 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5168,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1977,Z5943,Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R Z6701 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R Z7544 u88 88) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3849,(R Z7730 u118 118),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R Z5428 u90 90) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2163 108),Z6252,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),Z6868,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z475,(R (R (R Z4815 u32 32) u90 90) u96 96),Z475,Z475⟩,⟨Z1404,(R Z5580 u90 90),Z1404,Z1404⟩,⟨Z2360,(R (R Z6396 u88 88) u118 118),Z2360,Z2360⟩,⟨Z3216,Z7157,Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R (R Z5005 u32 32) u76 76) u96 96),Z709,Z709⟩,⟨Z1773,(R (R Z5765 u100 100) u120 120),Z1773,Z1773⟩,⟨Z2541,Z6587,Z2541,Z2541⟩,⟨Z3399,Z7453,Z3399,Z3399⟩⟩,⟨⟨(R Z964 u81 81),(R Z5231 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2027,Z5982,Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z6744,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R Z7566 u88 88) u118 118),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3652,Z7581,(R u1 Z6 1)⟩,⟨Z970,(R (R Z5260 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z2032 38),Z5995,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2850 127),(R Z6765 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z281 70),Z3861,Z7773,(R u70 Z281 70)⟩,⟨Z1186,(R (R Z5443 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2172,Z6267,Z2172,Z2172⟩,⟨(R u127 Z3062 127),Z6880,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,(R Z4822 u90 90),Z484,Z484⟩,⟨(R Z1415 u32 32),Z5597,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u38 Z2365 38),Z6404,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3226,Z7167,Z3226,Z3226⟩⟩,⟨⟨Z716,(R (R (R Z5011 u32 32) u76 76) u96 96),Z716,Z716⟩,⟨(R Z1789 u33 33),(R Z5772 u100 100),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6596 u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3420,Z7465,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,Z7629,(R u1 Z89 1)⟩,⟨Z1006,(R Z5317 u100 100),Z1006,Z1006⟩,⟨Z2048,Z6026,Z2048,Z2048⟩,⟨(R u49 Z2921 49),(R Z6791 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,Z7805,(R u79 Z335 79)⟩,⟨Z1260,Z5484,Z1260,Z1260⟩,⟨Z2229,Z6298,Z2229,Z2229⟩,⟨Z3108,(R Z7084 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4865 u100 100) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,(R (R Z5658 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2397,Z6448,Z2397,Z2397⟩,⟨(R u127 Z3250 127),(R Z7316 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5074 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1830 34),(R Z5820 u120 120),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2634 113),Z6627,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R (R Z7499 u88 88) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7665 u118 118),Z141⟩,⟨Z1064,(R (R (R Z5370 u32 32) u96 96) u120 120),Z1064,Z1064⟩,⟨(R Z2108 u33 33),Z6135,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2984,Z6817,Z2984,Z2984⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4532 u32 32) u96 96),Z7850,(R u70 Z383 70)⟩,⟨Z1300,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨Z2318,(R Z6344 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z7110,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1517,Z1517⟩,⟨(R Z2477 u44 44),(R Z6486 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),(R Z7381 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5142 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),Z5853,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2688,(R Z6668 u118 118),Z2688,Z2688⟩,⟨Z3542,(R Z7519 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z3823,Z7705,(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨(R u82 (R u70 Z1119 70) 82),(R Z5412 u120 120),(R u82 (R u70 Z1119 70) 82),(R u82 (R u70 Z1119 70) 82)⟩,⟨(R u34 Z2141 34),Z6166,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3015 u90 90),Z6852,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4770 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z5560 u90 90),Z1388,Z1388⟩,⟨Z2348,(R Z6376 u88 88),Z2348,Z2348⟩,⟨Z3197,Z7141,Z3197,Z3197⟩⟩,⟨⟨(R Z692 u6 6),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5743 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6527 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z7421 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z938,(R Z5184 u120 120),Z938,Z938⟩,⟨Z2004,Z5966,Z2004,Z2004⟩,⟨(R Z2750 u118 118),Z6707,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3589,(R (R Z7550 u88 88) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3680,Z7587,(R (R u1 Z18 1) u33 33)⟩,⟨Z978,(R (R Z5264 u32 32) u96 96),Z978,Z978⟩,⟨Z2036,Z6003,Z2036,Z2036⟩,⟨Z2871,Z6773,Z2871,Z2871⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),Z3866,Z7781,(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨Z1194,Z5453,Z1194,Z1194⟩,⟨Z2181,Z6278,Z2181,Z2181⟩,⟨Z3082,(R Z7054 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4848,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2375,Z6416,Z2375,Z2375⟩,⟨(R u63 Z3232 63),Z7171,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5020 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1810,(R (R Z5776 u100 100) u120 120),Z1810,Z1810⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6604,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3436,Z7471,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z7634,(R u1 Z100 1)⟩,⟨Z1016,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1016,Z1016⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6107,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2946 113),(R Z6797 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4212 u32 32) u96 96),(R Z7817 u118 118),(R u79 Z344 79)⟩,⟨Z1280,(R Z5507 u120 120),Z1280,Z1280⟩,⟨(R u108 Z2274 108),Z6314,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,(R Z7089 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z579,Z4883,Z579,Z579⟩,⟨Z1494,(R (R Z5662 u32 32) u96 96),Z1494,Z1494⟩,⟨Z2401,Z6459,Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z7329,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5102 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1843 u44 44),Z5827,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,Z6638,Z2647,Z2647⟩,⟨Z3500,(R Z7504 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z160,Z3771,(R Z7671 u118 118),Z160⟩,⟨(R Z1074 u81 81),(R (R Z5379 u100 100) u120 120),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2113,Z6143,Z2113,Z2113⟩,⟨Z2990,Z6823,Z2990,Z2990⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4548 u32 32) u96 96),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1309 u18 18),(R (R (R Z5538 u32 32) u90 90) u96 96),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2328,(R Z6352 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z7115,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4917 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1534,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1534,Z1534⟩,⟨(R u108 Z2492 108),Z6492,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3272 63),(R Z7395 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5146 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5864,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2697 u100 100),Z6690,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3553,(R Z7535 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,Z7714,(R u1 Z213 1)⟩,⟨Z1153,(R Z5419 u90 90),Z1153,Z1153⟩,⟨(R u34 Z2145 34),(R Z6238 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3019 63),Z6856,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4788 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z5567 u90 90),Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R Z6386 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3201,Z7145,Z3201,Z3201⟩⟩,⟨⟨(R Z696 u6 6),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5748 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6571,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z7427,Z3357,Z3357⟩⟩,⟨⟨Z948,(R (R Z5197 u32 32) u96 96),Z948,Z948⟩,⟨Z2010,Z5971,Z2010,Z2010⟩,⟨(R u38 Z2769 38),Z6732,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3613,(R (R Z7555 u88 88) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,Z7609,(R u65 Z28 65)⟩,⟨Z989,(R Z5271 u100 100),Z989,Z989⟩,⟨Z2040,Z6014,Z2040,Z2040⟩,⟨Z2878,Z6778,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z308 15),Z3875,Z7793,(R u15 Z308 15)⟩,⟨(R Z1204 u32 32),(R (R Z5458 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2212 u44 44),Z6284,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),Z7065,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4853 u32 32) u96 96),Z512,Z512⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5610 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2381,Z6428,Z2381,Z2381⟩,⟨(R u63 Z3237 63),Z7304,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5039 u76 76) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R (R Z5780 u100 100) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6616,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R Z7488 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7640,(R u65 Z117 65)⟩,⟨Z1046,(R (R Z5341 u32 32) u96 96),Z1046,Z1046⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6114 u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R Z6802 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z359,(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7828 u118 118),Z359⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5517 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6323,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3117 108),(R Z7094 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4892,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1499,(R Z5706 u120 120),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6466,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z7340,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5111 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),Z5839,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2665,(R Z6648 u118 118),Z2665,Z2665⟩,⟨Z3510,(R Z7509 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z165,Z3794,(R Z7683 u118 118),Z165⟩,⟨Z1080,Z5393,Z1080,Z1080⟩,⟨Z2125,Z6148,Z2125,Z2125⟩,⟨Z2997,Z6830,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4737 u76 76) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z5543 u90 90) u100 100),Z1343,Z1343⟩,⟨Z2339,(R Z6360 u88 88),Z2339,Z2339⟩,⟨Z3177,Z7120,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4927 u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5734 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u108 Z2498 108),Z6503,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7400 u88 88),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5152 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z5871,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u49 Z2701 49),Z6698,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,(R Z7539 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3842,Z7722,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1171,(R Z5424 u90 90),Z1171,Z1171⟩,⟨Z2155,Z6246,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6865,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4797,Z471,Z471⟩,⟨Z1398,(R (R Z5574 u90 90) u120 120),Z1398,Z1398⟩,⟨(R u38 Z2357 38),(R Z6391 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3210,Z7151,Z3210,Z3210⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5752 u32 32) u96 96),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2535 113),Z6579,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,Z7440,Z3394,Z3394⟩⟩,⟨⟨Z952,(R (R (R Z5224 u32 32) u90 90) u96 96),Z952,Z952⟩,⟨Z2019,(R Z5976 u88 88),Z2019,Z2019⟩,⟨(R u63 Z2811 63),Z6739,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,(R Z7563 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3701,Z7615,(R u1 Z37 1)⟩,⟨(R u82 Z999 82),(R Z5313 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z2044 38),Z6019,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2884,Z6784,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7799,(R u15 Z320 15)⟩,⟨Z1236,(R (R Z5462 u32 32) u96 96),Z1236,Z1236⟩,⟨(R u108 Z2219 108),Z6290,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),Z7074,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4857 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1471,Z1471⟩,⟨Z2390,Z6438,Z2390,Z2390⟩,⟨(R u63 Z3242 63),(R Z7309 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5055 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u34 Z1822 34),(R (R Z5787 u100 100) u120 120),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2623 113),Z6620,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7494 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7657,(R u65 Z128 65)⟩,⟨Z1053,(R (R Z5366 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2096,Z6120,Z2096,Z2096⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩,⟨⟨(R Z377 u6 6),(R (R (R Z4513 u32 32) u96 96) u100 100),(R Z7832 u118 118),(R Z377 u6 6)⟩,⟨Z1292,(R (R Z5522 u90 90) u100 100),Z1292,Z1292⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z7101,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4898 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1507,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6478,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7351 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5127 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z5845,Z1911,Z1911⟩,⟨Z2669,Z6660,Z2669,Z2669⟩,⟨Z3525,(R Z7514 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3810,Z7698,(R (R Z188 u66 66) u76 76)⟩,⟨(R (R Z1101 u6 6) u18 18),Z5402,(R (R Z1101 u6 6) u18 18),(R (R Z1101 u6 6) u18 18)⟩,⟨Z2133,Z6159,Z2133,Z2133⟩,⟨Z3008,Z6836,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4748 u76 76) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5547 u90 90) u100 100),Z1370,Z1370⟩,⟨Z2343,(R Z6372 u88 88),Z2343,Z2343⟩,⟨Z3190,Z7125,Z3190,Z3190⟩⟩,⟨⟨Z671,(R Z4936 u76 76),Z671,Z671⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5739 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2513 49),Z6518,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3320,(R Z7408 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R Z5169 u120 120),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1978,(R Z5947 u118 118),Z1978,Z1978⟩,⟨(R u113 Z2739 113),(R Z6702 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R Z7545 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3854,Z7731,(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z5430 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2165 108),Z6259,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3051 127),Z6870,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z478,(R (R Z4816 u90 90) u100 100),Z478,Z478⟩,⟨Z1408,(R (R Z5581 u90 90) u120 120),Z1408,Z1408⟩,⟨Z2361,(R Z6398 u88 88),Z2361,Z2361⟩,⟨Z3219,Z7159,Z3219,Z3219⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1783,(R Z5768 u100 100),Z1783,Z1783⟩,⟨(R u49 Z2542 49),Z6590,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7458,Z3412,Z3412⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z5232 u90 90) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2028,Z5984,Z2028,Z2028⟩,⟨Z2829,Z6745,Z2829,Z2829⟩,⟨Z3642,Z7567,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,Z7582,(R u1 Z8 1)⟩,⟨Z975,(R (R Z5261 u32 32) u96 96),Z975,Z975⟩,⟨(R u38 Z2033 38),Z5996,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),Z6767,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3862,(R Z7774 u118 118),(R u70 Z287 70)⟩,⟨Z1188,Z5449,Z1188,Z1188⟩,⟨(R u108 Z2174 108),Z6268,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),(R Z6881 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z485,(R (R Z4823 u90 90) u120 120),Z485,Z485⟩,⟨Z1418,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1418,Z1418⟩,⟨(R u38 Z2366 38),Z6406,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3227 u118 118),(R Z7168 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z5014 u76 76) u100 100),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1791 u33 33),(R Z5773 u100 100),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6599,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3432,(R Z7466 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R Z7630 u118 118),(R u1 Z90 1)⟩,⟨(R u82 Z1010 82),(R Z5324 u120 120),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2049,Z6027,Z2049,Z2049⟩,⟨(R u49 Z2932 49),(R Z6793 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4008 u32 32) u96 96),Z7812,(R u79 Z340 79)⟩,⟨Z1273,(R Z5500 u120 120),Z1273,Z1273⟩,⟨Z2241,Z6302,Z2241,Z2241⟩,⟨(R u108 Z3109 108),(R Z7086 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z562 u76 76),Z4876,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1482,(R (R Z5659 u32 32) u96 96),Z1482,Z1482⟩,⟨(R Z2398 u102 102),Z6450,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),(R Z7317 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5077 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1831 34),Z5824,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2635 113),Z6628,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7500 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3764,Z7666,Z146⟩,⟨(R Z1070 u81 81),(R (R Z5371 u32 32) u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2109 u33 33),Z6136,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2986,Z6818,Z2986,Z2986⟩⟩,⟨⟨Z386,(R (R Z4536 u32 32) u96 96),(R Z7851 u118 118),Z386⟩,⟨Z1301,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨Z2319,Z6346,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,(R (R Z4911 u76 76) u100 100),Z643,Z643⟩,⟨Z1518,(R (R Z5725 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2478,(R Z6488 u118 118),Z2478,Z2478⟩,⟨(R u63 Z3267 63),Z7387,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5143 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5854 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6670,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3545,(R (R Z7520 u88 88) u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3826,Z7708,Z194⟩,⟨Z1129,Z5414,Z1129,Z1129⟩,⟨Z2142,Z6168,Z2142,Z2142⟩,⟨(R Z3016 u90 90),Z6853,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4773 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z5561 u90 90),Z1389,Z1389⟩,⟨(R u38 Z2350 38),(R Z6378 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3198,Z7142,Z3198,Z3198⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6528 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7422,Z3351,Z3351⟩⟩,⟨⟨Z939,Z5186,Z939,Z939⟩,⟨Z2006,Z5967,Z2006,Z2006⟩,⟨(R u38 Z2756 38),(R Z6710 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3591,(R Z7551 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7602,(R u65 Z24 65)⟩,⟨Z980,(R (R (R Z5265 u32 32) u96 96) u120 120),Z980,Z980⟩,⟨Z2037,Z6004,Z2037,Z2037⟩,⟨Z2872,Z6775,Z2872,Z2872⟩⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u102 102),Z3868,(R Z7785 u118 118),(R (R u70 (R Z298 u66 66) 70) u102 102)⟩,⟨Z1195,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1195,Z1195⟩,⟨(R Z2187 u98 98),Z6280,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3086,Z7057,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z4849 u32 32) u96 96) u100 100),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2377,Z6420,Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z7172 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5032 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R Z5777 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6607,Z2594,Z2594⟩,⟨Z3437,(R Z7472 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7635,(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),(R Z5333 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6108,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),(R Z6798 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4272 u32 32) u96 96),Z7820,(R u79 Z346 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5509 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2280 108),Z6315,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3113 108),(R Z7091 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z586,(R Z4886 u120 120),Z586,Z586⟩,⟨Z1495,(R Z5665 u100 100),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6460,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7330 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨Z2653,Z6639,Z2653,Z2653⟩,⟨Z3501,(R Z7505 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z161,Z3773,Z7672,Z161⟩,⟨(R Z1075 u81 81),(R Z5380 u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2115,Z6144,Z2115,Z2115⟩,⟨Z2991,Z6826,Z2991,Z2991⟩⟩,⟨⟨Z397,(R (R Z4552 u32 32) u96 96),Z397,Z397⟩,⟨Z1311,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z1311,Z1311⟩,⟨Z2329,(R Z6354 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z7116 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4918 u76 76) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1535,(R (R Z5731 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u108 Z2493 108),Z6498,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3291 127),Z7396,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5147 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5867 u120 120),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6691,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3560,(R Z7536 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3830,Z7715,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1154,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1154,Z1154⟩,⟨Z2146,(R Z6240 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6859,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4789 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5568 u90 90),Z1394,Z1394⟩,⟨Z2354,(R Z6387 u88 88),Z2354,Z2354⟩,⟨Z3202,Z7148,Z3202,Z3202⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4978 u76 76) u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5749 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z7431,Z3359,Z3359⟩⟩,⟨⟨Z949,(R Z5208 u90 90),Z949,Z949⟩,⟨Z2013,Z5972,Z2013,Z2013⟩,⟨(R u38 Z2773 38),(R Z6734 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3620,(R Z7556 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7610 u118 118),(R u65 Z30 65)⟩,⟨Z990,(R Z5276 u100 100),Z990,Z990⟩,⟨(R u38 Z2041 38),Z6015,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2880,(R Z6779 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R Z7794 u118 118),(R u15 Z309 15)⟩,⟨Z1205,(R (R Z5459 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2214 u44 44),(R Z6286 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),(R Z7066 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4854 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z5612 u100 100),Z1447,Z1447⟩,⟨Z2384,Z6434,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z7305 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5047 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R Z5781 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6617,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7489 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7641 u118 118),(R u65 Z118 65)⟩,⟨Z1048,(R (R Z5352 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2083,(R Z6115 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6803 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z372,(R (R Z4381 u90 90) u100 100),Z7829,Z372⟩,⟨(R Z1287 u81 81),(R (R Z5518 u90 90) u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6327,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3119,Z7095,Z3119,Z3119⟩⟩,⟨⟨(R Z590 u44 44),Z4893,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1500,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6467,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),Z7346,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5112 u90 90) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R Z5840 u120 120),Z1886,Z1886⟩,⟨Z2666,Z6651,Z2666,Z2666⟩,⟨Z3517,(R (R Z7510 u88 88) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z166,Z3795,Z7684,Z166⟩,⟨Z1085,(R Z5394 u120 120),Z1085,Z1085⟩,⟨Z2128,Z6155,Z2128,Z2128⟩,⟨Z3002,Z6831,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R (R Z5544 u90 90) u100 100),Z1364,Z1364⟩,⟨Z2340,(R Z6366 u88 88),Z2340,Z2340⟩,⟨Z3182,Z7121,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),(R Z4929 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5735 u32 32) u96 96) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2504,Z6504,Z2504,Z2504⟩,⟨Z3317,(R Z7403 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u82 Z903 82),(R Z5153 u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5872 u120 120),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u49 Z2707 49),Z6699,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3570,(R Z7542 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3847,Z7727,(R u65 Z232 65)⟩,⟨Z1174,(R Z5426 u90 90),Z1174,Z1174⟩,⟨(R u34 Z2156 34),Z6248,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3045 127),Z6866,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R Z4799 u90 90),Z472,Z472⟩,⟨Z1402,(R Z5577 u90 90),Z1402,Z1402⟩,⟨Z2358,(R (R Z6394 u88 88) u118 118),Z2358,Z2358⟩,⟨Z3213,Z7155,Z3213,Z3213⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1765,(R Z5762 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6580,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7441,Z3395,Z3395⟩⟩,⟨⟨Z953,(R (R Z5225 u90 90) u100 100),Z953,Z953⟩,⟨Z2024,Z5978,Z2024,Z2024⟩,⟨(R u63 Z2814 63),Z6741,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R (R Z7564 u88 88) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3703,(R Z7616 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u82 Z1000 82),Z5314,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u38 Z2045 38),(R Z6022 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2885,Z6785,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z328 79),Z3882,Z7800,(R u79 Z328 79)⟩,⟨Z1254,(R (R Z5463 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u108 Z2223 108),Z6292,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,(R Z7080 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4858 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R (R Z5655 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2393,(R Z6442 u118 118),Z2393,Z2393⟩,⟨(R u63 Z3247 63),(R Z7312 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5059 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1824,(R Z5788 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2624 113),(R Z6622 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7495 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7660,(R u65 Z129 65)⟩,⟨Z1057,(R (R Z5367 u32 32) u96 96),Z1057,Z1057⟩,⟨(R Z2104 u33 33),Z6122,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2977,Z6811,Z2977,Z2977⟩⟩,⟨⟨Z378,(R (R (R Z4516 u32 32) u96 96) u100 100),Z7839,Z378⟩,⟨Z1294,(R Z5527 u90 90),Z1294,Z1294⟩,⟨Z2300,Z6339,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z7106,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4905 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1508,Z1508⟩,⟨Z2454,Z6480,Z2454,Z2454⟩,⟨(R u127 Z3263 127),Z7374,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5847 u120 120),Z1912,Z1912⟩,⟨Z2670,Z6662,Z2670,Z2670⟩,⟨Z3528,(R Z7515 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z3813,Z7701,(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R u82 Z1107 82),Z5404,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2134,(R Z6162 u118 118),Z2134,Z2134⟩,⟨Z3012,(R Z6837 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R Z4754 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1371,Z1371⟩,⟨Z2344,(R Z6373 u88 88),Z2344,Z2344⟩,⟨Z3194,(R Z7126 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z677,(R (R Z4938 u76 76) u90 90),Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6520,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R (R Z7409 u88 88) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),Z5174,(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z1998,Z5958,Z1998,Z1998⟩,⟨(R u113 Z2743 113),(R Z6703 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7546 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3858,(R Z7732 u118 118),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z5432 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2166 108),Z6260,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3056 127),Z6873,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z480,(R Z4818 u90 90),Z480,Z480⟩,⟨Z1409,(R Z5583 u90 90),Z1409,Z1409⟩,⟨(R u38 Z2362 38),(R Z6399 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3222,Z7160,Z3222,Z3222⟩⟩,⟨⟨(R u70 Z712 70),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1786 u33 33),(R Z5769 u100 100),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2543 49),Z6591,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,Z7461,Z3413,Z3413⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5236 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2029,Z5986,Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z6746 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,Z7571,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35309 ok35309)
